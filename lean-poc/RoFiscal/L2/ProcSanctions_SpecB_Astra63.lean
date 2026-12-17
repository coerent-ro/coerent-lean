-- ABOUTME: Models Romanian procedure, excise, local relief and administrative sanctions from pinned legislation.
-- ABOUTME: Separates statutory triggers, deadlines, evidence and monetary consequences for Lane S.
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T09
import RoFiscal.Generated.CF.T10
import RoFiscal.BatchC.Provenance
import RoFiscal.BatchD.Provenance

namespace RoFiscal.L2.ProcSanctions_SpecB_Astra63
open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.BatchC.Provenance RoFiscal.BatchD.Provenance

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Archive identities. A zero paragraph key identifies the whole article. -/
def matchesFiscal (t : ATree) (key : Cite) : Bool :=
  match t.find key.art with
  | none => false
  | some a =>
    !a.repealed && (if key.para == 0 then a.textSha == key.textSha else
      match a.paras.find key.para with
      | none => false
      | some p => !p.repealed && !p.eliminated && p.textSha == key.textSha)

def citesT09 : List Cite := [
  ⟨41200, 0, 0x2bcec90e1ac99cb44d6c9c707d8dccb678dd0c5d075f133a80c5b61c1cdc1d9d⟩,
  ⟨41200, 100, 0xb09958058c1b32e32bd6cd4539854ffb87210c5b68ee45c11fc86c4389f6ea95⟩,
  ⟨41200, 200, 0x7bfcf2a26343fc296c8de7e9a5aa8d7e8c025224868cec17e35f50ceeb6025af⟩,
  ⟨41200, 300, 0x75a958335107c43142c3ead74e797af2880e0716cff7c9014db0a61f172a5369⟩,
  ⟨41200, 400, 0x03f504df6f89f32d91d46acc886d5384341fdb687427bfdbaf1834e21e50120f⟩,
  ⟨41200, 500, 0x53b1fc1094c7b87dfe73c247ea1910018a806359f67dd97176d5a61865f2284c⟩,
  ⟨41200, 600, 0xfebd94367def89baed566ce85b75b031685a28aa809031d45629dc10790786c9⟩,
  ⟨41200, 700, 0xdaaef15948c40f469a636fb2b407ed4b90f10b239d94856c9e2f8e4c71a7d0b7⟩,
  ⟨41200, 800, 0x5160b613e0f6db096bb73a66254cba252437786cce931b9b2e10c3649ba2f96c⟩,
  ⟨41200, 900, 0x9eb105c5fd21cfb857b6efaefab62ef9cbcf058fde76aa71c41c0bce75f9c669⟩,
  ⟨41300, 0, 0xf3fa8d013e6d97c914f813a22f396fe788bcfb85a6945e34c35b032d4e8348bd⟩,
  ⟨41300, 100, 0xf65f7242bc82aa99956a97470e28c123f97d05ad95027d06e6fc174574eb06e7⟩,
  ⟨41300, 101, 0xa0f62f221dcc565d04006a231c7f2ec29a70224c4a1aeca6a9ee8a40bc94db79⟩,
  ⟨41300, 200, 0x1d190ec831c5d2acba32f9e6c3c669270287e2bbae4c17dab8b3be634397e7d7⟩,
  ⟨41300, 201, 0x571b964a8bb881fe8b283715f3e203044273cc11d1191a01224c726ce3b620d4⟩,
  ⟨41300, 300, 0xd85731e4c53dde5a42a6b945a01a061ecc12924785cbc4a944b69c7f1ab5d7eb⟩,
  ⟨41300, 400, 0x0a18cf36107f1b20c1acea093ac8a88d1a9776c3a5182edec14fdbf4649352f3⟩,
  ⟨41300, 500, 0x0039da0975703b23e57674d7824f3bc2f6e7a6a33c73168500d9a99014c9db33⟩,
  ⟨41400, 0, 0x8ffac40480f5f7c3a3622415b02e4309ec860647522f212d7e0b211883a5f953⟩,
  ⟨41400, 100, 0x6354ee28aae8435c943cebb1be846e06f4c646b38eea4a122c718f65f4d126e7⟩,
  ⟨41400, 200, 0x2bc1fff1c1b0a12c1b02a45e03e340a119418f44afdeb78d1f241b0cff91d5ca⟩,
  ⟨41400, 300, 0xc58ef6126af5be3a4e16baaf02c98de9395052a977be8d47e3ee84907068c08f⟩,
  ⟨41400, 400, 0xab368ad4760ba7629720d9a15890ba6b95d6a59f0effba3b5c89f6dc320b3075⟩,
  ⟨41400, 500, 0x146e5bd85e92160e8735babf06440d37c5a2e15d8644ae7797a289ad01776d00⟩,
  ⟨41400, 600, 0x5bcc4b814f8e26071cfbe227814d076288f9924196c271be85aac234aecbc550⟩,
  ⟨41400, 700, 0x19d030b8e4ca10e50441387cbd1fe662fe0144f87475734920c4558acd6a9921⟩,
  ⟨41401, 0, 0x8e854f7dc26d2bc8a96e38fd4371114a53dca3362bc936232a82489bca8eaa3f⟩,
  ⟨41401, 100, 0x91074af381927e19d727508e0c88c63e69539aeb535ff29016b8e9e21ab63b24⟩,
  ⟨41401, 200, 0x4ed6996cf23dcc6f3927e318814d6fa65639f6246ea2c658586ba8fbdb2e18f2⟩,
  ⟨41401, 300, 0x07e31f5d925590cc2665979e3180c5ab65132f62c6b6ad34eccdda5d297928cf⟩,
  ⟨41800, 0, 0x8a8b79d40a624e8b39111b340257cad4a4546a21617f0002b35a38cccc0e05cb⟩,
  ⟨41800, 100, 0x369d491e2157a9f34bafcb00683a223e99459e51638804de2623a7637775e3c5⟩,
  ⟨41800, 200, 0x15f8984912253d5e545931d012a257c7812cdd8f1bfc2c18883044750828c2ae⟩,
  ⟨41800, 300, 0x625ddfe5679b0c69005a101dce3966259e93177934eee6ba4b5cd8b32b6c0d91⟩,
  ⟨41800, 400, 0xdfffde1c6f9f87ec974a6157703410fade54a48a94d8b4204841e75e685778ac⟩,
  ⟨41800, 500, 0x4ac6e5495eb42840e7fc1747e67920fb78bb568003fc5f8edabb8b4d7265b5dc⟩,
  ⟨41900, 0, 0xf2355ff894bb26f4f2af4a89631c7a8be0a3b7c42c54cab4d65d616e7642c169⟩,
  ⟨41900, 100, 0xa49887138f083be1e4ac1d6b9429c40bca28621b91168f8d9dd955703b438570⟩,
  ⟨41900, 200, 0xacf937f3016c9405ef276368b8bd0f75aa1fbc39ab8c7a5a69c59f1176d87cfd⟩,
  ⟨41900, 300, 0xee6ad4ea1c12c61cdf2609eeeedd2cbca06b1fa3f441109e4d2e39abdf10db7e⟩,
  ⟨41900, 400, 0xb13cc72ce40fb6b66351e3e9246a445f65bbae90288a3711d1960390aca3ef63⟩,
  ⟨41900, 500, 0x0d39463068738265ff5700c140d8a2f6673f1933be8c7eb2db9a6011d8aed7b0⟩,
  ⟨41900, 600, 0xd4a4ea9069ecbfffd139e26a2778d39c2ec4829690decd46c785b408eb450604⟩,
  ⟨44900, 0, 0x0cd932915bf3873648ae61592d00e9e5c728bc33c14c3a06596b4b32b89e81fb⟩,
  ⟨44900, 100, 0xea08c5ffe61103342ce8dd422e2e3b25bca2f36e566e94e7bc85dc1e54baf304⟩,
  ⟨44900, 200, 0x1e617064bccdb608520f1c832298b34e4b5adf5dc693f36630c66cb10c353a44⟩,
  ⟨44900, 300, 0xd46a1f6f5a3e7d2cc9c1e8fb56404a3439ed1c3454b175f10d4c72d99799ceb6⟩,
  ⟨44900, 400, 0xf4506a83ebe14f4cb623470b16c6f58de89b756d7ab2dc7072c3cb4614b9526f⟩,
  ⟨44900, 500, 0x57e0bf015b124475307077ec9771f6f6f95449012e180dc1237b85c7542be766⟩,
  ⟨45000, 0, 0x4455fc5b218b7d3f623789ddb7f77c28cd558a40802545009ea2f1d6c8c55e13⟩,
  ⟨45000, 100, 0x58ea93e53e38c48ff59945b3141ed02d171a17f099a0b687f29684b17d33571b⟩,
  ⟨45000, 101, 0x57b25246232103a857f92f991682b3164aaf4ee94fa2982581893e035cbdcb57⟩,
  ⟨45000, 200, 0x6a14db482eea38720d2f7749a14a34d657e831ed3b3108e9b25ca80a507ac10f⟩,
  ⟨45100, 0, 0xa19b6f7a9defc82308de34c419fcbd9272944c121b3048d97680ff2328a9b3e3⟩]

theorem freshT09 : citesT09.length = 54 ∧
    citesT09.all (matchesFiscal RoFiscal.Generated.CF.T09.tree) = true := by decide +kernel

theorem rejectMutationsT09 : citesT09.all (fun c =>
    !matchesFiscal RoFiscal.Generated.CF.T09.tree {c with textSha := c.textSha ^^^ 1}) = true := by
  decide +kernel

def citesT10 : List Cite := [
  ⟨48600, 0, 0x7440f27f589a065ec2e5a99605b0e31c401df5918cdf206f8c52631b85543a83⟩,
  ⟨48600, 100, 0x483eaf5884a9f8f5e222ae52badea455e15b70979d15e29224749e3d2b7d49ae⟩,
  ⟨48600, 200, 0xc41ead40354449683bb7d85269bd1b40b768afd660fd2447818f73978c80bdb2⟩,
  ⟨48600, 300, 0x0e66a9239a6e65d2595f0ee8f2fa6c5c3a90b6603897e9bc838aa6bdd0adbe63⟩,
  ⟨48600, 400, 0xbccb88ede96b8172999a27a4993bd1eb7d02bb87d842029de031759cc7c63174⟩,
  ⟨48600, 500, 0x00f9c9326aae0827a767ab7768206567df18462ce6408df703ca1c0a322ca90b⟩,
  ⟨48600, 600, 0x81041c81a47bbe24254ba980d0b6aa2959a80ae08f889b0cfa39974decd8d72c⟩,
  ⟨48700, 0, 0x568cd341d8f2535d1114d4f0e7e9cd8212d2fcdf69322aa044373ca80d5252a2⟩]

theorem freshT10 : citesT10.length = 8 ∧
    citesT10.all (matchesFiscal RoFiscal.Generated.CF.T10.tree) = true := by decide +kernel

theorem rejectMutationsT10 : citesT10.all (fun c =>
    !matchesFiscal RoFiscal.Generated.CF.T10.tree {c with textSha := c.textSha ^^^ 1}) = true := by
  decide +kernel

def cpfSnapshotSha : Nat := 0x9f414d06315940faf30c1058bf45f482327b1f7108188d9b6a58c47679ab9ab0

def cpfArticlePins : List (String × Nat) := [
  ("75", 0xefae75c3e0f3dfff614bcad839e7b4c28efd751f798795e8891363aab2ce4325),
  ("76", 0xd9c3d1e91124d12bef88bbf605021a5cddfbed1bc5be22704337aa842ac5aa9c),
  ("77", 0x6d30cca12bb66b8e2c3ab0243089526e2298143dd04c9ae429279802c3aa5054),
  ("78", 0xa4c313b8189c07137edc2258797929038f8e1f565d962779f725d3b0d792dbf4),
  ("103", 0xf342869c6f8ca00e33176802f6e1c6a3f6f56d14bdbc811e8807960a133f9efd),
  ("105", 0x8863c9961c8c265247d6708f79f69900004791bd1ff88818ddebbd79e2d9893a),
  ("110", 0xcf9951b898627eaafaf19597999bfc83b1509eceee6a36d9456fd7617464cf5a),
  ("111", 0xb0bc49c26551a301b603b12eaae646335e5c8c3cb041b48e8138494cb7649a53),
  ("112", 0x7cea8bc8c67a19023ac5cfdeaef5eaf15678696e5dba736bc2d4d7e1426486d1),
  ("167", 0x11bae3348daafc83d011497351edfcf468616f5558093718e69aa8bebb0d80a2),
  ("168", 0x124e1612a4add357b36dbddbdfc053866961df4a611bd13104770816f877974c),
  ("170", 0x75a1d9d52442007eb2b9d0efc17fb94582a576e5629d112566388074f3077069),
  ("170^1", 0xe8d0032529a187795e57f08ce9d5f4d36f070c1a426b265ea6546b32890e6dd0),
  ("173", 0xcfc5ffded49b194c70ead7bbed1580daa7e57909cce44bb4910ac965e30a6b31),
  ("174", 0x3a43086572b32763b07765a54682c01c0a1c49b283094b5d5bcfc428fa1641af),
  ("176", 0x10386df57fa8141af13c9ceee4a38b9b6a717803de6e5624249b3e96e7e36e81),
  ("177", 0x2deab46079c43f792a34a57fb72697cc0cec7cd504ab6ce547938bc808833cab),
  ("178", 0x048be981a14e9592d770fa2f7de4d9dbdadd298eca37a744f418098eeaf131b9),
  ("179", 0x292ec2a3d7af0c03a4aeac72677a62a8bc5c350f9d6d12887495bfed5e6804e8),
  ("180", 0x315afc2480ac2745bea3670a7fc921cbe9859b43dce4438ed381f61b91c575a8),
  ("182", 0x9e9dae224eb764b5a3753aeab649c32ec136f77af1dfef4ea131d5b571a44048),
  ("183", 0x8f62ba76eddebe9ed83f4001df84b5a267b9cab8b01401c35caaf3b686b9c7ab),
  ("215", 0x514bddc42a91094906a13d82d6708057245c419059edd78630e3007aa35e80c0),
  ("216", 0xba7125311d349735b960ba572ebd12d1d796996ea6d45af7505f381a2585c745),
  ("217", 0x1311eb91b55cb7d62ff38005e9932b37e77419a1abbb8cbdfd072fbb0140b0a5),
  ("218", 0xc861c2ace405e1b4bd61a928c571786d45568701d3151a075beff053a4398294),
  ("219", 0xda242469634c20ab15659e24c4e749a898c536e0b6035949c39d2e76ea463a53),
  ("291", 0x23ebed9f9f8b3f2f3b6c3628dd029eee240568d7ccd5e5657170e9a7abf3221d),
  ("291^1", 0x69934dff70902418fb5684c01df8306e6465eaee54073f108f4f773e5f4f23c7),
  ("291^2", 0x7a12fddddc31afd4728dcc00ad653b5ea99c8414ab5060383de0396c4b75eea4),
  ("291^3", 0xbb056a59989e9febb7e7b1a2d6c6ec8e6f8a3c436638ac96af5ec48a82384f03),
  ("291^4", 0xf98865a9670e5205200722b98ba3db4b11b9b36c882ef58468a247dfc74244a6),
  ("291^5", 0x6f8481f2c72ec852900029a61b0214da2cc3baac2922a433ae538427ef00a70a),
  ("291^6", 0x83d685f4b049e6bb121659f27505cafea0a08a7079303b96485fc76ad442a645),
  ("291^7", 0x79760b4d8afd82406e5251d3352e46d9cc30ed263b0fb80e3e20ea1c1a7659a3),
  ("291^8", 0x27d4e2c2ec898eba87bbb3c58424b48685c7164bbf367d12d45747ac39493474),
  ("291^9", 0xffdfdc3803ed2811ec8b617792bd9da13d062e53327a4f2876543091a1712636),
  ("336", 0x16019e9d467da86bfeedc7f821fbd33ab35b111dcd08cec450bf0a781c7596aa),
  ("337", 0x3f50954637e8abed1a3bf700c97df9988fa722ba6ecbf27a461459cec66c02d7),
  ("337^1", 0x69557f7946351162ce8889762148ca8ba098ce3b25cd29901102f08ebe587f0d),
  ("338", 0xe60fefb8e2ed5d5129290e9b336cad844b31f196234a10c975d1a4aa0120f670),
  ("339", 0x6cdef4b401add49e37f44cb446782762fb4578aac672b1345a09a84b326c6a14),
  ("347", 0xf15505329ced2d5dcb21c79ce2b133ad8cce9d2639f8e3a1337396bb6e3ff956)]

theorem cpfIdentifiers : cpfArticlePins.length = 43 ∧
    (cpfArticlePins.map Prod.fst).Nodup := by decide +kernel

theorem localDerogationPin :
    (findBatchCSuppActPin "legea_137_2026").map (fun a => (a.docId, a.rawSha256)) =
      some ("312234", 0x55d0a7f688e65dd4303da814618dc45aa7d17d058c91f070e2866f1a9611f8f6) := by decide +kernel

def compliancePins : List (String × Bool × Nat) := [
  ("oug_70_2024_etva__art_3", false, 0xa925fcad57e77470cc1e014a0fc3f79e407481d73337176b0784780bd70b8e09),
  ("oug_70_2024_etva__art_4", false, 0xbc6e06960e68e7881095a88e8e624a70841f5ed30703635c6a8bf4d1725ab90b),
  ("oug_70_2024_etva__art_5", true, 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65),
  ("oug_70_2024_etva__art_7", true, 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65),
  ("oug_70_2024_etva__art_8", true, 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65),
  ("oug_70_2024_etva__art_12", false, 0x760256978380170117eb7868c54e61269b5021c28818552ca89a42c6d6f64c3c),
  ("oug_70_2024_etva__art_16", true, 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65),
  ("oug_70_2024_etva_hist_2025_09_01__art_5", false, 0x9a8378e8742b448a5b64bf47624360e45c857bb19a58400aeca1d5154a5d2eaf),
  ("oug_70_2024_etva_hist_2025_09_01__art_7", false, 0x0fe388df61b7adda817bb947c1180544dd7bf25ec034306b7c75780f373bf875),
  ("oug_70_2024_etva_hist_2025_09_01__art_8", false, 0xd570bf50755a067ed15ea39646692ef9530450d53a331bfd9d1dd6df711a4fa8),
  ("oug_70_2024_etva_hist_2025_09_01__art_16", false, 0xef7a273c6b09c81c6c921735bf85fa7d5d6eda48f07b077b5ae94b068b33f54f),
  ("legea_70_2015_numerar__art_1", false, 0x46bcc674e3c5b22e57fa38147adeb7a13a099e51a30689d879e396dea12a0005),
  ("legea_70_2015_numerar__art_3", false, 0x55a1bdac41b738e9fd028f87a07b3df8a6100e69fc75d5541c1cf791e55c64cf),
  ("legea_70_2015_numerar__art_4", false, 0x86f37b017e5f1a866ec2eb835a3a8248470449ca483da0c3622a63af0497b08d),
  ("legea_70_2015_numerar__art_4_2", false, 0x6094f250288cd10e6ff003db634ca4332ee577108801a261c50e63c9d3cb16f1),
  ("legea_70_2015_numerar__art_5", false, 0x449e93161b02dc417bab1f59491d5556b53a8d7e45e17c6d37f49b988d278082),
  ("legea_70_2015_numerar__art_12", false, 0xfa833b3a88c82551d5807ed7757c932ac094198efb5aaead16112c95675b0a37),
  ("oug_28_1999_amef__art_1", false, 0x6ce4726e79f5ef12627e1b2e8a034d727b220a080e6ab6db25cd9ed427c0ce3b),
  ("oug_28_1999_amef__art_3_1", false, 0xf61a8e1c17d09771d89057272b8cda0b8281815d5900ad67e1373c85b0a9b8a8),
  ("oug_28_1999_amef__art_10", false, 0xf2c09c99129aa54c7dc0850f94fe698961714f8f5374052ecd37f127a48f272e),
  ("oug_28_1999_amef__art_11", false, 0xea81ddb1cdf5354e83bb3357e05493234596548dcc2c730fc0d461d218c89024),
  ("legea_82_1991_contabilitate__art_28", false, 0xa24941e785b50c64ff61016c2d18be3ae511021e84b9cf50bd00c94c5447fff8),
  ("legea_82_1991_contabilitate__art_36", false, 0x7034fdfa0b69e30cf15bceb2cf6f9bd483728343269485ca3a5f4ab3758c32de),
  ("legea_82_1991_contabilitate__art_37", false, 0x6dfa9243926d10fbe90607864be99c7aae0537618266aafd8f1e888f8a077094),
  ("legea_82_1991_contabilitate__art_41", false, 0xb82fee2101eaffdfbd457e0e858bfe9d21d659bbff945879c97a42d65f858c57),
  ("legea_82_1991_contabilitate__art_42", false, 0x1ef397a50fb7285f5d97f3b2e1aad4d5b95587fe5391836f8fc46c11abf735c7),
  ("omfp_1802_2014_ordin__art_1", false, 0xa3929678bfbe2f64be1d92fb19a01c95ff5cb17dee8932953e41833ee031e359),
  ("omfp_1802_2014_ordin__art_2", false, 0x7b0f5282d967b214291662540c84272adb15650b41abc728a05426d685ddfc53),
  ("omfp_1802_2014_reglementari__pct_9", false, 0x1e28e4c5b9ae25bf0ad09b05d390e975ec85ad8d83bc3b2f02c5493d066a8b42),
  ("omfp_1802_2014_reglementari__pct_10", false, 0x8b8f3f918e28fb93ed8c9a644fea60654ec860f1fcf41437975d333971db8391),
  ("omfp_1802_2014_reglementari__pct_12", false, 0xafd0e409002a30dcdb2c9fe8db92ceb40ee3e7d6ec46cb9fbf25303d7748c434),
  ("omfp_1802_2014_reglementari__pct_13", false, 0xa7675db84e49eba58b057153ac146718ff76fdd7a2cac25ce70680f7b2f5f926),
  ("omfp_1802_2014_reglementari__pct_563", false, 0x7aab19879c506b6ae1b9e19ef79ea9b9ff277a9d5c07065d4ed7d4d12d6a8e65),
  ("legea_448_2006_handicap__art_78", false, 0x691e6ced6d88614ebc711fe1baf92b41175a3231ee4c64635814d57f020f3964),
  ("og_2_2001_contraventii__art_8", false, 0x7d52f6b7aed3a74dea9c1cd759b530f34602a5c16d70ee5340c45f8e6a522b74),
  ("og_2_2001_contraventii__art_13", false, 0x2933c2d4b9c5d6734ab70248696129e6dd509e82dabc379f8a894bbc7f0e919d),
  ("og_2_2001_contraventii__art_14", false, 0x7af7544a990802e0d8fcc11c0112bb651a51d2b4adf57f60dde8b8f026f87002),
  ("og_2_2001_contraventii__art_28", false, 0x5bfb106c6c96301e0cdf398b61c6a80996cbf03188f23386a050a3e2f8d048dc),
  ("og_2_2001_contraventii__art_31", false, 0x5950d5e30a187a0131847cbf06319a34be2651de6615204b07e7fa89c9f25f69)]

theorem complianceFresh : compliancePins.length = 39 ∧
    compliancePins.all (fun (k, r, h) =>
      (findBatchDArticlePin k).map (fun a => (a.repealed, a.textSha256)) == some (r, h)) = true := by
  decide +kernel

def complianceDocuments : List (String × Nat × Nat) := [
  ("oug_70_2024_etva", 0x5a47d2e534d3ae2f1531600f2b80c926f2d88e40d84c6366e9c68f20fc72177b, 0x0f06b034ebec96dfadd12904a580dd656b7f3b34d6dfd7672d1cb92fc9c25034),
  ("oug_70_2024_etva_hist_2025_09_01", 0x20c076790ae67cd1e3567ae4ee425e53081af88f8d9f67c0913e85fe804e1d26, 0x92d14bfd22a47f7759c4a765b4bcc66029c8183fa272ec027b881dd116898d2f),
  ("legea_70_2015_numerar", 0xe7f1095a795a151d2abc7e9745b3792c5a2bf0424b8074e88b5b8ab5c95d141a, 0x622d49fcc5e8923d3f4e826e8130dac1d87e5954959b5dea4acd43d91a7735e2),
  ("oug_28_1999_amef", 0x985ae336a444e5281d8049925e8fd60ac1e32db199d1af427e3066bfd48a476c, 0xe2dedf446f31a2edd15e76ce72d238f63c7cb6118f4e02e8e84f432f4cf9dc3a),
  ("legea_82_1991_contabilitate", 0x837456fe4bf34a8de8a9a54bad5a78e9295dfa2833b37d0d68e2ac0e39dc2fe6, 0xfdf809969c1c58fefb5a93b9087d709e9a7f6576d47b8843fa8b8d7d53da1c68),
  ("omfp_1802_2014_ordin", 0x0282df233455f4ac1ea005f9cb94f7610bef3ce9719347634cacba5b52da87bd, 0xc097b56d06660db9c3d1a8df9f1356f90782900e3be1e0899f71c349eb354c43),
  ("omfp_1802_2014_reglementari", 0x02f2f3219cbd24a19500e2fdec092e080af2e6f2eda4c26e16f12bde320a22d8, 0x7995dbde2f12f198e35e93917ab31bc2d0a248925c0c5d2f5f027ef3add691e3),
  ("legea_448_2006_handicap", 0x0ba7bee85a158165a90b96064defd598832ffe79e0b3cebca3ea0da3db12fbce, 0x836e3bd4ca9f05eaa88414f37cb43f40f884e67347acf4dfd02f16ac4aade2e5),
  ("og_2_2001_contraventii", 0xcd6c6fe43e23ba3202cc9bf1494b9452db9df9f9d938a5e4b00786b24539dcca, 0x17bf48c38e394974eced8fbee72366744a1c3170964fdfae86cf3643fc107ba6)]

theorem documentsFresh : complianceDocuments.length = 9 ∧
    complianceDocuments.all (fun (k, h, x) =>
      (findBatchDLawPin k).map (fun a => (a.rawSha256, a.keyExtractSha256)) == some (h, x)) = true := by
  decide +kernel

/- Monetary quantities are exact lei unless a different unit is in the field name.
   A Day is an epoch day. Month arithmetic clips to the last day in a shorter month.
   Statutory periods are separated from procedural adjustments under CPF 75.
   The caller supplies the governing clear-day convention and a covered calendar. -/
private def chain {α β : Type} (x : Verdict α) (f : α → Verdict β) : Verdict β :=
  match x with
  | .value a => f a
  | .blocked b => .blocked b
  | .ask q yes no => .ask q (chain yes f) (chain no f)

local instance : Monad Verdict where
  pure := Verdict.value
  bind := chain

private def requireKnown {α : Type} (ref : Nat) : Option α → Verdict α
  | some a => .value a
  | none => .blocked (.disputed ref)

private def invalid {α : Type} (art : Nat) : Verdict α := .blocked (.conflict art art)

structure Band where
  low : Nat
  high : Nat
deriving DecidableEq, Repr

def noFine : Band := ⟨0,0⟩

inductive Person where
  | large | medium | otherLegal | individual
deriving DecidableEq, Repr

def Person.major (p : Person) : Bool := p == .large || p == .medium

structure Date where
  year : Int
  month : Nat
  day : Nat
  valid : validDate year month day = true
deriving DecidableEq, Repr

def Date.serial (x : Date) : Day := ymd x.year x.month x.day
def Date.index (x : Date) : Int := 12 * x.year + x.month - 1
def Date.last (x : Date) : Day := ymd x.year x.month (daysInMonth x.year x.month)
def monthDay (index : Int) (day : Nat) : Day :=
  let m := (index % 12).toNat + 1
  let y := index / 12
  ymd y m (min day (daysInMonth y m))
def Date.addMonths (x : Date) (n : Nat) : Day := monthDay (x.index + n) x.day
def Date.endAfter (x : Date) (n : Nat) : Day := monthDay (x.index + n) 31

structure Calendar where
  first : Day
  last : Day
  closed : List Day
  exceptionalOpen : List Day
deriving DecidableEq, Repr

def Calendar.working (cal : Calendar) (d : Day) : Verdict Bool :=
  if d < cal.first || d > cal.last then .blocked (.outOfScope 75)
  else if cal.exceptionalOpen.contains d && cal.closed.contains d then invalid 75
  else .value (cal.exceptionalOpen.contains d ||
    (decide ((d + 3) % 7 < 5) && !cal.closed.contains d))

private def seekWorking (cal : Calendar) : Nat → Day → Nat → Verdict Day
  | 0, _, _ => .blocked (.outOfScope 75)
  | fuel + 1, d, left => do
    let ok ← cal.working d
    if ok && left ≤ 1 then return d
    seekWorking cal fuel (d+1) (if ok then left - 1 else left)

def roll (cal : Calendar) (d : Day) : Verdict Day :=
  seekWorking cal (cal.last - d + 1).toNat d 1

def addWorking (cal : Calendar) (d : Day) (n : Nat) : Verdict Day :=
  if n == 0 then .value d else seekWorking cal (cal.last - d).toNat (d+1) n

inductive DayRule where
  | elapsed | clearDays
deriving DecidableEq, Repr

def term (cal : Calendar) (rule : DayRule) (start : Day) (days : Nat) : Verdict Day :=
  roll cal (start + days + if rule == .clearDays then 1 else 0)

def workingDelay (cal : Calendar) (due filed : Day) : Verdict Nat :=
  (List.range (filed - due).toNat).foldlM (fun n (i : Nat) => do
    let w ← cal.working (due + i + 1)
    return if w then n+1 else n) 0

/- CPF 76-78, 347. Pre-Code running terms and causes are governed independently. -/
inductive Extension where
  | unchanged
  | authority (setByAuthority justified : Bool) (newLimit : Day)
  | minister (central justified orderIssued : Bool) (newLimit : Day)
deriving DecidableEq, Repr

def changeLimit (original : Day) : Extension → Verdict Day
  | .unchanged => .value original
  | .authority set reason d =>
    if set && reason && d ≥ original then .value d else invalid 76
  | .minister central reason order d =>
    if central && reason && order then .value d else invalid 76

def currentCodeTerm (began : Day) : Verdict Unit :=
  if began < ymd 2016 1 1 then .blocked (.missing [.historicalText 347 1]) else .value ()

inductive Evidence where
  | applicant (authorizedExtraDays : Nat)
  | domesticAuthorityOrThirdParty
  | foreignTaxAuthority
deriving DecidableEq, Repr

structure EvidenceWait where
  source : Evidence
  requested : Date
  received : Day
deriving DecidableEq, Repr

structure RequestPeriod where
  registered : Day
  inspectionAfterRiskReview : Option Day
  evidence : List EvidenceWait
  inspectionStops : List (Day × Day)
deriving DecidableEq, Repr

structure Resolution where
  limit : Day
  inspectionNoticeBy : Option Day
  evidenceNoticeRequired : Bool
deriving DecidableEq, Repr

private def insertByDay {α : Type} (key : α → Day) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByDay key x ys

/-- Stable for same-day events, whose within-day order is supplied by the caller. -/
private def byDay {α : Type} (key : α → Day) (xs : List α) : List α :=
  xs.foldr (insertByDay key) []

/-- Count a union of half-open intervals once, including nested or overlapping waits. -/
def coveredDays (ranges : List (Day × Day)) : Nat :=
  let ordered := byDay Prod.fst ranges
  let step (s : Option Day × Nat) (r : Day × Day) :=
    let cutoff := max r.1 (s.1.getD r.1)
    (some (max r.2 cutoff), s.2 + (r.2 - cutoff).toNat)
  (ordered.foldl step (none,0)).2

def evidenceRange (e : EvidenceWait) : Day × Day :=
  let cap := match e.source with
    | .applicant days => e.requested.addMonths 2 + days
    | .domesticAuthorityOrThirdParty => e.requested.addMonths 3
    | .foreignTaxAuthority => e.requested.addMonths 6
  (e.requested.serial, min cap e.received)

def resolveRequest77 (cal : Calendar) (r : DayRule) (p : RequestPeriod) : Verdict Resolution := do
  currentCodeTerm p.registered
  let insp := p.inspectionAfterRiskReview.isSome
  let suspended := !p.inspectionStops.isEmpty
  if (suspended && !insp) || p.inspectionAfterRiskReview.any (· < p.registered) then
    invalid 77
  else
    let waits := if suspended then p.inspectionStops else p.evidence.map evidenceRange
    let mut due := p.registered + (if insp then 90 else 45) + (if r == .clearDays then 1 else 0)
    let mut seen := []
    for w in byDay Prod.fst waits do
      if w.1 < p.registered || w.2 < w.1 || w.1 > due then
        return ← invalid 77
      let extra := coveredDays (w :: seen) - coveredDays seen
      due := due + extra
      seen := w :: seen
    let notice ← match p.inspectionAfterRiskReview with
      | none => pure none
      | some x => do
        if x > due then return ← invalid 77
        pure (some (← term cal r x 5))
    let thirdParty := p.evidence.any (fun e => match e.source with
      | .applicant _ => false
      | _ => true)
    return ⟨← roll cal due, notice, !suspended && thirdParty⟩

structure Timeliness where
  resumedLimit : Day
  protectedThrough : Option Day
  timely : Bool
deriving DecidableEq, Repr

/-- A proven impediment stops commencement or pauses the running period.
    Within 60 days of cessation Art. 78(2) also excludes accessories and sanctions. -/
def forceMajeure78 (cal : Calendar) (r : DayRule) (starts due filed : Day)
    (prevented : Bool) (began ceased : Day) : Verdict Timeliness := do
  if starts > due || began > ceased then return ← invalid 78
  let base ← roll cal due
  if !prevented || ceased < starts || began > base then return ⟨base,none,decide (filed ≤ base)⟩
  let resumed ← roll cal (due + (ceased - max began starts).toNat)
  let grace ← term cal r ceased 60
  return ⟨resumed,some grace,decide (filed ≤ max resumed grace)⟩

/- CPF 103 and 105. An unregistered return has no filing date. -/
inductive Submission where
  | registry (registered : Day)
  | postWithConfirmation (posted : Day)
  | wrongOfficeRegistered (registered : Day)
  | refusedAtDesk
  | portal (received : Day) (initialValid completionErrors : Bool) (validResubmission : Option Day)
deriving DecidableEq, Repr

structure Filing where
  filed : Option Day
  forwardBy : Option Day
deriving DecidableEq, Repr

def filing103 (cal : Calendar) (due : Date) : Submission → Verdict Filing
  | .registry d | .postWithConfirmation d => .value ⟨some d,none⟩
  | .refusedAtDesk => .value ⟨none,none⟩
  | .wrongOfficeRegistered d => do return ⟨some d,some (← addWorking cal d 5)⟩
  | .portal d ok errors fixed =>
    if ok && errors || fixed.any (· < d) then invalid 103
    else if ok then .value ⟨some d,none⟩
    else if errors && d ≤ due.serial && fixed.any (· ≤ due.last) then .value ⟨some d,none⟩
    else .value ⟨fixed,none⟩

inductive Correction where
  | informative
  | vat (clerical : Bool)
  | assessment (withinLimitation inspectionInScope reserveCancelled
      statutoryCondition finalJudgment legalBasisStated : Bool)
deriving DecidableEq, Repr

inductive CorrectionRoute where
  | rectifying | fiscalCode | anafProcedure | ignoredDuringInspection | barred
deriving DecidableEq, Repr

def correction105 : Correction → CorrectionRoute
  | .informative => .rectifying
  | .vat material => if material then .anafProcedure else .fiscalCode
  | .assessment within inspect cancelled condition judgment reason =>
    if inspect then .ignoredDuringInspection
    else if !within || (cancelled && (!(condition || judgment) || !reason)) then .barred
    else .rectifying

/- CPF 110-112, 215-219, 182(5). One timeline per enforceable title.
   The anniversary is returned separately from its procedural roll. -/
inductive Right where
  | assess (taxYear : Int)
  | criminalAssessment (act : Date) (finalConviction : Bool)
  | collect (rightYear : Int)
  | refund (rightYear : Int)
  | interest (settlementOrFinalDecisionYear : Int)
deriving DecidableEq, Repr

def Right.origin : Right → Verdict Date
  | .assess y => .value ⟨y+1,7,1,by simp [validDate, daysInMonth]⟩
  | .criminalAssessment d true => .value d
  | .criminalAssessment _ false => .blocked (.disputed 11004)
  | .collect y | .refund y | .interest y => .value ⟨y+1,1,1,by simp [validDate, daysInMonth]⟩

def Right.months : Right → Nat
  | .criminalAssessment .. => 120
  | _ => 60

inductive StopCause where
  | inspection (withinLegalDuration : Bool)
  | evasion | inactivity | criminalReferral | deceasedPendingSuccessors
  | executionStayed | paymentFacility | concealedAssets
  | otherStatutory
deriving DecidableEq, Repr

inductive ResetCause where
  | lateReturn | rectification | recognition | payment | enforcementAct
  | summons | insolvencyMinutes | otherStatutory
deriving DecidableEq, Repr

inductive Event where
  | stop (start stopExclusive : Day) (reason : StopCause)
  | reset (when : Date) (reason : ResetCause)
deriving DecidableEq, Repr

def Event.atDay : Event → Day
  | .stop d _ _ => d
  | .reset d _ => d.serial

def allowsStop : Right → StopCause → Bool
  | _, .otherStatutory => true
  | .assess _, c | .criminalAssessment .., c =>
    match c with
    | .inspection _ | .evasion | .inactivity | .criminalReferral | .deceasedPendingSuccessors => true
    | _ => false
  | .collect _, c => c == .executionStayed || c == .paymentFacility || c == .concealedAssets
  | _, _ => false

def allowsReset : Right → ResetCause → Bool
  | _, .otherStatutory => true
  | .assess _, c | .criminalAssessment .., c =>
    c == .lateReturn || c == .rectification || c == .recognition
  | .collect _, c =>
    c == .payment || c == .recognition || c == .enforcementAct || c == .summons || c == .insolvencyMinutes
  | _, _ => false

structure Limitation where
  original : Day
  anchor : Day
  anniversary : Day
  lastDay : Day
  firstSummonsSeen : Bool
deriving DecidableEq, Repr

def prescription (cal : Calendar) (kind : Right) (history : List Event) : Verdict Limitation := do
  let start ← kind.origin
  currentCodeTerm start.serial
  let mut anchor := start
  let mut pauses : List (Day × Day) := []
  let mut summoned := false
  let mut expiry := start.addMonths kind.months
  for e in byDay Event.atDay history do
    if e.atDay < ymd 2016 1 1 then return ← (.blocked (.missing [.historicalText 347 2]) : Verdict Limitation)
    if e.atDay ≤ (← roll cal expiry) then
      match e with
      | .stop lo hi cause =>
        if hi < lo || !allowsStop kind cause then return ← invalid 216
        if cause != .inspection false && hi > anchor.serial then
          pauses := (max lo anchor.serial, hi) :: pauses
      | .reset d cause =>
        if !allowsReset kind cause then return ← invalid 217
        if !(cause == .summons && summoned) && d.serial ≥ anchor.serial then
          anchor := d
          pauses := (pauses.filter (fun p => p.2 > d.serial)).map (fun p => (max p.1 d.serial,p.2))
        if cause == .summons then summoned := true
      expiry := anchor.addMonths kind.months + coveredDays pauses
  return ⟨start.serial,anchor.serial,expiry,← roll cal expiry,summoned⟩

inductive ExpiryEffect where
  | openRight | stopIssuing | stopCollectionAndWriteOff (latePaymentRefundable : Bool)
  | writeOffRefund | offsetPreserved | barInterest
deriving DecidableEq, Repr

def expiryEffect (kind : Right) (l : Limitation) (asOf : Day) (compensated : Bool) : ExpiryEffect :=
  if asOf ≤ l.lastDay then .openRight else
    match kind with
    | .assess _ | .criminalAssessment .. => .stopIssuing
    | .collect _ => .stopCollectionAndWriteOff false
    | .refund _ => if compensated then .offsetPreserved else .writeOffRefund
    | .interest _ => .barInterest

/- CPF 167. Dates and approved limits attach to the claim, not to the subsequent notice. -/
inductive Maturity where
  | due (date : Day)
  | vatReturn (statutoryDue : Day) (approved : Nat)
  | refundApplication (filed : Day) (approved : Nat)
  | decisionCommunicated (onDay : Day)
  | rectificationFiled (onDay : Day)
  | writReceived (onDay : Day)
  | excessPayment (paid : Day)
  | annualCit (returnDue : Day) (unpaidAdvances : Nat)
  | annualIncome (decisionIssued : Day) (unpaidAdvances : Nat)
  | distribution (minutes : Day)
  | withholding (returnDue : Day)
  | assignment (notified : Day)
deriving DecidableEq, Repr

def matureClaim (amount : Nat) : Maturity → Day × Nat
  | .vatReturn d cap | .refundApplication d cap => (d,min amount cap)
  | .annualCit d adv | .annualIncome d adv => (d,amount - adv)
  | .due d | .decisionCommunicated d | .rectificationFiled d | .writReceived d
  | .excessPayment d | .distribution d | .withholding d | .assignment d => (d,amount)

inductive VatOffsetPool where
  | ordinary | preOpening | postOpening | postRestructuring | preRestructuring
deriving DecidableEq, Repr

/-- Include contractually provided running accessories in the scheduled pool
    under paragraph (13). For insolvency the flag denotes the creditors' table. -/
def eligibleDebt167 (pool : VatOffsetPool) (scheduled : Bool) : Bool :=
  match pool with
  | .ordinary => true
  | .postOpening | .postRestructuring => !scheduled
  | .preOpening | .preRestructuring => scheduled

structure OffsetFacts where
  amount : Nat
  maturity : Maturity
  reciprocalSameAuthority : Bool
  certainLiquidOn : Option Day
  debtDue : Day
  sameKindCustoms : Nat
  sameBudgetOther : Nat
  otherBudgets : List Nat
  performedOn : Day
deriving DecidableEq, Repr

structure Offset where
  effective : Option Day
  noticeDue : Option Day
  customs : Nat
  sameBudget : Nat
  other : List Rat
  residual : Nat
deriving DecidableEq, Repr

/-- All supplied debts must be eligible, mature and in the same maturity cohort.
    Allocate to the representative first and then to members in authority order (9),(9^1). -/
def priorityOffsets (available : Nat) : List Nat → List Nat
  | [] => []
  | debt :: rest => min available debt :: priorityOffsets (available - debt) rest

def compensate167 (cal : Calendar) (r : DayRule) (f : OffsetFacts) : Verdict Offset := do
  let (mature,credit) := matureClaim f.amount f.maturity
  let untouched : Offset := ⟨none,none,0,0,f.otherBudgets.map (fun _ => 0),credit⟩
  if !f.reciprocalSameAuthority || credit == 0 then return untouched
  let effective := max (max mature f.debtDue) (← requireKnown 16704 f.certainLiquidOn)
  if effective > f.performedOn then return ← invalid 167
  let customs := min credit f.sameKindCustoms
  let same := min (credit - customs) f.sameBudgetOther
  let total := f.otherBudgets.sum
  let rest := min (credit - customs - same) total
  let shares := f.otherBudgets.map (fun (a : Nat) => if total == 0 then (0 : Rat) else (a : Rat)*rest/total)
  if customs + same + rest == 0 then return untouched
  return ⟨some effective,some (← term cal r f.performedOn 7),customs,same,shares,credit-customs-same-rest⟩

inductive RefundBasis where
  | requested (p : RequestPeriod)
  | annualIncome (decisionServed : Day)
  | attachmentExcess (collected : Day)
  | protectedTransfer (p : RequestPeriod)
deriving DecidableEq, Repr

def refundDeadline168 (cal : Calendar) (r : DayRule) : RefundBasis → Verdict Day
  | .annualIncome d => term cal r d 60
  | .attachmentExcess d => addWorking cal d 5
  | .requested p | .protectedTransfer p => do return (← resolveRequest77 cal r p).limit

structure RefundSplit where
  offset : Nat
  retained : Nat
  paid : Nat
deriving DecidableEq, Repr

/-- CPF 168(5)-(6),(8)-(12). Prior retained amounts release only above ten lei. -/
def refund168 (basis : RefundBasis) (amount arrears priorRetained : Nat)
    (incomeOrSocial cashRequested entitledRecipient : Bool) : Verdict RefundSplit :=
  let protectedFunds := match basis with | .protectedTransfer _ => true | _ => false
  let total := amount + priorRetained
  let offset := if protectedFunds then 0 else min total arrears
  let balance := total - offset
  if !entitledRecipient then .value ⟨0,0,0⟩
  else if priorRetained > 0 && !incomeOrSocial then invalid 168
  else if incomeOrSocial && !cashRequested && !protectedFunds &&
      (total < 10 || (priorRetained > 0 && total == 10)) then .value ⟨offset,balance,0⟩
  else .value ⟨offset,0,balance⟩

/-- CPF 168(7), euro equivalent of confiscated currency, converted at final judgment. -/
def confiscatedRefund168 (euros : Rat) (bnrLeiPerEuroAtJudgment : Option Rat) : Verdict Rat := do
  let rate ← requireKnown 16807 bnrLeiPerEuroAtJudgment
  if euros < 0 || rate ≤ 0 then return ← invalid 168
  return euros*rate

inductive Recovery where
  | payerRegularization (rectifyTaxReturn correctInformationIfNeeded : Bool)
  | centralAuthority | dividendRegularization | premature | prescribed | requiresReserveReview
deriving DecidableEq, Repr

def withholding170 (withinTerm payerGoneOrInsolvent reserveLifted lateResidenceCertificate : Bool) :
    Recovery :=
  if !withinTerm then .prescribed
  else if payerGoneOrInsolvent then .centralAuthority
  else if reserveLifted && !lateResidenceCertificate then .requiresReserveReview
  else .payerRegularization false true

def dividend170_1 (filed limit : Day) (paid : Bool) (returned approval : Option Day) :
    Verdict Recovery := do
  if filed > limit then return .prescribed
  let trigger ← requireKnown 17001 (if paid then returned else approval)
  return if filed < trigger then .premature else .dividendRegularization

/- CPF 173-180. Apply per principal tranche. No rate is inferred under insolvency law. -/
structure Cost where
  interest : Rat
  latePenalty : Rat
  localIncrease : Rat
deriving DecidableEq, Repr

inductive Debt where
  | principal | fine | ancillary | enforcementCosts | judicialCosts | confiscationOrEquivalent
deriving DecidableEq, Repr

inductive Settlement where
  | ordinary (paid : Day)
  | earlierExtinction (paid : Day) (notConsumedElsewhere : Bool) (laterSettlement : Day)
  | bankFailure (debited settled : Day)
  | compensation (effective167 : Day)
  | insolvency
  | dissolution (registered : Day) (finalAnnulment : Option Day) (settled : Day)
deriving DecidableEq, Repr

def centralCosts (cal : Calendar) (kind : Debt) (amount : Nat) (due : Day)
    (s : Settlement) (nonDeclarationPenalty : Bool) : Verdict Cost := do
  if kind != .principal || amount == 0 then return ⟨0,0,0⟩
  let (start,stop) ← match s with
    | .ordinary d | .compensation d => pure (due,d)
    | .earlierExtinction d free later =>
      if d > later then invalid 173 else pure (due,if free then d else later)
    | .bankFailure debit settled => do
      if settled < debit then return ← invalid 177
      pure (max due (← addWorking cal debit 3),settled)
    | .insolvency => .blocked (.unresolvedRef 179)
    | .dissolution reg annulled d =>
      if annulled.any (· < reg) then invalid 180
      else pure (due,if annulled.isSome then d else min d (reg-1))
  let units : Rat := (amount : Rat) * (stop - start).toNat / 10000
  return ⟨2 * units,if nonDeclarationPenalty then 0 else units,0⟩

def monthFractions (due paid : Date) : Nat :=
  if paid.serial ≤ due.serial then 0
  else (paid.index - due.index).toNat + (if due.serial == due.last then 0 else 1)

def local183 (amount : Nat) (due paid : Date) : Rat :=
  (amount : Rat) * monthFractions due paid / 100

inductive InterestOrigin where
  | ordinary (effectiveDeadline : Date)
  | annulled (extinguished : Date) (annulmentFinal : Date) (damagesRequested art107_5 : Bool)
  | refusalOverturned (originalDeadline finalDecision : Date)
deriving DecidableEq, Repr

def restitution182 (cal : Calendar) (localBudget : Bool) (amount : Nat) (origin : InterestOrigin)
    (settled : Date) (interestRequest : Option Day) : Verdict Rat := do
  let some request := interestRequest | return 0
  let (base,inclusiveFirst,year) ← match origin with
    | .ordinary d => pure (d,false,settled.year)
    | .refusalOverturned d decision => pure (d,false,decision.year)
    | .annulled d final damages special => do
      if damages || special then return 0
      else if d.serial > final.serial || settled.serial < d.serial then invalid 182
      else pure (d,true,final.year)
  let lim ← prescription cal (.interest year) []
  if request > lim.lastDay || settled.serial < base.serial then return 0
  let n := if localBudget then monthFractions base settled +
      (if inclusiveFirst && (base.serial == base.last || base.serial == settled.serial) then 1 else 0)
    else (settled.serial - base.serial).toNat + (if inclusiveFirst then 1 else 0)
  return (amount : Rat) * n / (if localBudget then 100 else 5000)

/- Automatic exchange. These are outer statutory dates. "Without delay" is
   recorded independently. Annex-only domestic deadlines are not inferred. -/
inductive DacDuty where
  | incomeExchange (availabilityFYEnd : Date)
  | accountsExchange (periodStart : Day) (periodEnd : Date) (fieldsHtoK : Bool)
  | categoryNotice (periodStart : Day)
  | legacyRulings
  | advanceRuling (issued : Date)
  | rulingReceipt (received : Day) (centralDirectoryLive : Bool)
  | statistics
  | cbcrFiling (fyStart : Day) (fyEnd : Date)
  | cbcrExchange (fyStart : Day) (fyEnd : Date) (firstReport : Bool)
  | marketableUpdate (lastReport : Date)
  | arrangementUse
  | arrangementExchange (reported : Date)
  | firstArrangementExchange
  | platformDomestic | cryptoDomestic
  | platformCorrection
  | cryptoCorrection (notified : Day)
  | cryptoRegistration (reportingPeriodEnd : Day) (exceptedProvider fulfilledElsewhere : Bool)
  | authorizedProviders (reportingYear : Int)
  | missingParentReturn (domesticNotice : Day)
  | platformExchange (periodStart : Day) (periodEnd : Date)
  | cryptoExchange (periodStart : Day) (periodEnd : Date)
  | correction291_9
  | missingExchangeReason (received : Day)
  | missingExchangeDelivery (received : Day)
deriving DecidableEq, Repr

inductive Deadline where
  | byDay (limit : Day)
  | before (exclusive : Day)
  | noFixedDay
  | promptly (outer : Option Day)
  | annually
  | inapplicable
deriving DecidableEq, Repr

def exchangeMonths (starts : Day) (ends : Date) (floorDate : Day) (months : Nat) :
    Verdict Deadline :=
  if starts > ends.serial then invalid 291
  else if starts < floorDate then .value .inapplicable
  else .value (.byDay (ends.addMonths months))

def dacDeadline (cal : Calendar) : DacDuty → Verdict Deadline
  | .incomeExchange e => .value (.byDay (e.addMonths 6))
  | .accountsExchange s e extra =>
    exchangeMonths s e (ymd (if extra then 2026 else 2016) 1 1) 9
  | .categoryNotice s =>
    if s ≥ ymd 2026 1 1 then .value (.before (ymd 2026 1 1))
    else if s ≥ ymd 2025 1 1 then .value (.before (ymd 2024 1 1)) else .value .inapplicable
  | .legacyRulings => .value (.before (ymd 2018 1 1))
  | .advanceRuling d =>
    let half := if d.month ≤ 6 then 6 else 12
    .value (.promptly (some (monthDay (12*d.year + half - 1 + 3) 31)))
  | .rulingReceipt d live => do
    if live then return .inapplicable
    return .promptly (some (← addWorking cal d 7))
  | .statistics | .arrangementUse => .value .annually
  | .cbcrFiling s e => exchangeMonths s e (ymd 2016 1 1) 12
  | .cbcrExchange s e first => exchangeMonths s e (ymd 2016 1 1) (if first then 18 else 15)
  | .marketableUpdate d => .value (.byDay (d.addMonths 3))
  | .arrangementExchange d =>
    let q := (d.month-1)/3
    .value (.byDay (monthDay (12*d.year + 3 * ((q : Int)+1)) 31))
  | .firstArrangementExchange => .value (.byDay (ymd 2020 10 31))
  | .platformDomestic => .blocked (.unresolvedRef 2910501)
  | .cryptoDomestic => .blocked (.unresolvedRef 2910601)
  | .platformCorrection => .value .noFixedDay
  | .cryptoCorrection d => .value (.byDay (d+30))
  | .cryptoRegistration d exempt elsewhere =>
    if exempt || elsewhere then .value .inapplicable else .value (.before d)
  | .authorizedProviders year => .value (.byDay (ymd year 12 31))
  | .missingParentReturn d => .value (.byDay (d+90))
  | .platformExchange s e => exchangeMonths s e (ymd 2023 1 1) 2
  | .cryptoExchange s e => exchangeMonths s e (ymd 2026 1 1) 9
  | .correction291_9 => .value (.promptly none)
  | .missingExchangeReason d => .value (.promptly (some (d+30)))
  | .missingExchangeDelivery d => .value (.byDay (d+90))

/-- Article 291(1^1)-(2). The annual two-category disclosure and
    the prospective four/five-category notifications are distinct. -/
def incomeData291 (periodStart : Day) : Bool × Nat × Option Nat :=
  (decide (periodStart ≥ ymd 2024 1 1),2,
    if periodStart ≥ ymd 2026 1 1 then some 5
    else if periodStart ≥ ymd 2025 1 1 then some 4 else none)

/-- Article 291^1(6)-(6^2). Supply the mentioned underlying value in euros,
    counting distinct assets once. An omitted value means none was stated. -/
def individualRuling (cal : Calendar) (issued : Date) (underlying : Option Rat)
    (determinesResidence excludedWithholding : Bool) : Verdict Deadline :=
  if underlying.any (· < 0) then invalid 29101
  else if issued.serial ≤ ymd 2026 1 1 || (!determinesResidence &&
      (excludedWithholding || !underlying.any (· > 1500000))) then .value .inapplicable
  else dacDeadline cal (.advanceRuling issued)

def mustReportRole291 (heldOnDec31_2025 electronic : Bool) (periodEnd : Date) : Bool :=
  !heldOnDec31_2025 || periodEnd.year != 2027 || electronic

inductive ArrangementFiler where
  | intermediary | assistant (advice : Day) | relevantTaxpayer
deriving DecidableEq, Repr

/-- 291^4(2),(3),(10). The first implementation step starts the principal
    intermediary's clock immediately. The taxpayer's clock starts the next day.
    An absent trigger means it did not occur. Supply all events to select the earliest. -/
def dac6Window (filer : ArrangementFiler) (available ready firstStep : Option Day) :
    Verdict (Day × Day) :=
  let triggers := match filer with
    | .assistant d => [d+1]
    | _ => [available.map (·+1),ready.map (·+1),
        firstStep.map (fun d => if filer == ArrangementFiler.intermediary then d else d+1)].filterMap id
  match triggers.min? with
  | none => .blocked (.disputed 29104)
  | some d => .value (d,d+29)

inductive ReportingDuty where
  | report | writtenNoticeOthers | writtenNoticeTaxpayer | lawyerException | alreadyReported
deriving DecidableEq, Repr

def dac6Duty (privileged consent lawyer anotherIntermediary proofSameInformation : Bool) :
    ReportingDuty :=
  if proofSameInformation then .alreadyReported
  else if !privileged || consent then .report
  else if !anotherIntermediary then .writtenNoticeTaxpayer
  else if lawyer then .lawyerException else .writtenNoticeOthers

inductive Restriction where
  | none | closeOrWithhold | prohibitExchange
deriving DecidableEq, Repr

def missingDiligence (crypto supplied : Bool) (requested asOf : Day)
    (reminders : List Day) : Verdict Restriction :=
  if reminders.any (fun d => d ≤ requested || d > asOf) || asOf < requested then invalid 291
  else if supplied || reminders.length < 2 || asOf < requested+60 then .value .none
  else .value (if crypto then .prohibitExchange else .closeOrWithhold)

def revocationWindow (secondReminder : Day) : Day × Day := (secondReminder+30,secondReminder+90)
def retention291 (periodEnd : Date) : Day × Day := (periodEnd.addMonths 60,periodEnd.addMonths 120)
def accessOrderDueHour (notifiedHour : Int) : Int := notifiedHour + 24

inductive ExchangeState where
  | normal
  | deferred (optOutEnd : Day)
  | deferredWithDomesticTopUp (domesticStart : Day)
deriving DecidableEq, Repr

/-- 291^7(4)-(5), 291^8. Supply the actual first qualifying FY for this recipient.
    The first exchange has a fixed outer bound even where receipt is late. -/
def topUpExchange (state : ExchangeState) (firstFY currentFY filingDue received : Day) :
    Verdict (Option (Day × Day)) :=
  let earliest := max (ymd 2023 12 31) (match state with
    | .normal => ymd 2023 12 31
    | .deferred last => last+1
    | .deferredWithDomesticTopUp start => start)
  let first := currentFY == firstFY
  let lo := if first then max received (ymd 2026 12 1) else received
  let hi := if first then filingDue+180 else max filingDue received + 90
  if firstFY < earliest || filingDue < currentFY || received < currentFY then invalid 29108
  else if currentFY < firstFY then .value none
  else if lo > hi then .blocked (.conflict 29107 29108)
  else .value (some (lo,hi))

/- CPF 336. Letter names with cedillas are spelled sComma and tComma below.
   Classify the conduct under (1) before applying (2), keeping special units. -/
inductive Breach336 where
  | a_b_iThroughM | c | d | eThroughH | n_r
  | o_p (evadedLei : Rat)
  | s | sComma | t
  | tComma (accounts : Nat) | tComma1 (accounts : Nat) | tComma2to4 | tComma5
  | u | v | w | x | y_aa_bb_ddThroughHh | z | cc (lastSanction : Option Day) (stillUnregistered : Bool)
  | ii (accounts : Nat) | z1 | z2 | jj | kk_ll_oo | mm_nn | pp
  | incomeOrSingle | residenceQuestionnaire | guarantee45 | overdueLocal
deriving DecidableEq, Repr

inductive Authority where
  | fiscal | designated | economicInspection | localDesignee
deriving DecidableEq, Repr

inductive Measure where
  | none | revoke | blockAccess | requestFundingHold
deriving DecidableEq, Repr

structure Penalty336 where
  band : Band
  units : Nat
  measure : Measure
  authority : Authority
  assessedOnRepresentative : Bool
deriving DecidableEq, Repr

def fine336 (offence : Breach336) (p : Person) (association : Bool) (onDay : Day) :
    Verdict Penalty336 := do
  let who := if association then Person.individual else p
  let sized (a b c d : Nat) : Band := if who.major then ⟨a,b⟩ else ⟨c,d⟩
  let units := match offence with
    | .tComma n | .tComma1 n | .ii n => n
    | _ => 1
  if units == 0 then return ← invalid 336
  let officer := match offence with
    | .t => Authority.designated
    | .z1 => .economicInspection
    | .z2 => .localDesignee
    | _ => .fiscal
  let measure := match offence with
    | .z => Measure.revoke
    | .cc (some d) true => if onDay > d+30 then .blockAccess else .none
    | .z1 => .requestFundingHold
    | _ => .none
  let band ← match offence with
    | .c => pure (sized 25000 27000 6000 8000)
    | .d => pure (sized 5000 7000 1000 1500)
    | .eThroughH => pure (sized 12000 14000 2000 3500)
    | .a_b_iThroughM => pure (sized 1000 5000 500 1000)
    | .n_r => pure (sized 4000 10000 2000 5000)
    | .o_p x =>
      if x < 0 then invalid 336
      else if x ≤ 50000 then pure (sized 4000 6000 1000 1500)
      else if x ≤ 100000 then pure (sized 12000 14000 4000 6000)
      else pure (sized 25000 27000 6000 8000)
    | .s => pure ⟨10000,50000⟩
    | .sComma | .t | .z2 => pure ⟨1000,5000⟩
    | .tComma _ | .ii _ => pure ⟨2000,5000⟩
    | .tComma1 _ => pure ⟨5000,10000⟩
    | .tComma5 => pure (if who == .individual then ⟨10000,50000⟩ else ⟨20000,100000⟩)
    | .u => pure ⟨30000,50000⟩
    | .v => pure ⟨70000,100000⟩
    | .x => pure ⟨5000,30000⟩
    | .cc prior _ =>
      if prior.any (· > onDay) then invalid 336
      else pure ⟨20000,if measure == .blockAccess then 100000 else 50000⟩
    | .z1 => pure ⟨2000,10000⟩
    | .kk_ll_oo => pure ⟨50000,150000⟩
    | .pp => pure ⟨10000,30000⟩
    | .w | .y_aa_bb_ddThroughHh | .z | .tComma2to4 | .jj | .mm_nn => pure ⟨20000,100000⟩
    | .incomeOrSingle => if p == .individual && !association then pure ⟨50,500⟩ else invalid 336
    | .residenceQuestionnaire => if p == .individual && !association then pure ⟨50,100⟩ else invalid 336
    | .guarantee45 => pure (sized 2500 5000 500 1000)
    | .overdueLocal => .blocked (.unresolvedRef 493)
  return ⟨band,units,measure,officer,association⟩

def Penalty336.total (p : Penalty336) : Band := ⟨p.band.low*p.units,p.band.high*p.units⟩

inductive ReturnOffence where
  | late | inaccurate (correctedByNext priorFinding nonImputableCorrection : Bool)
deriving DecidableEq, Repr

def fine337 (saft : Bool) : ReturnOffence → Band
  | .late => ⟨1000,5000⟩
  | .inaccurate byNext found excused =>
    if excused || (byNext && (saft || !found)) then noFine else ⟨500,1500⟩

/- Fiscal Code Title VIII. Quantities use pieces, grams and millilitres. -/
structure TravelGoods where
  cigarettes : Nat
  cigarillosUpTo3g : Nat
  cigars : Nat
  smokingGrams : Nat
  spiritsMl : Nat
  intermediateMl : Nat
  allWineMl : Nat
  sparklingMl : Nat
  beerMl : Nat
deriving DecidableEq, Repr

def within413 (q : TravelGoods) : Bool :=
  q.cigarettes ≤ 800 && q.cigarillosUpTo3g ≤ 400 && q.cigars ≤ 200 &&
  q.smokingGrams ≤ 1000 && q.spiritsMl ≤ 10000 && q.intermediateMl ≤ 20000 &&
  q.allWineMl ≤ 90000 && q.sparklingMl ≤ 60000 && q.beerMl ≤ 110000

inductive ExciseRoute where
  | acquisitionState | commercialRomania | atypicalEnergyRomania | distanceSale417
deriving DecidableEq, Repr

/-- An intra-EU movement for Romanian consumption. The occasional character
    is established under the joint order, independently of guide quantities. -/
def personal413 (q : TravelGoods) (individual personal atypicalEnergy distanceSale : Bool)
    (occasional ownUseEvidence : Option Bool) : Verdict ExciseRoute := do
  if q.sparklingMl > q.allWineMl then return ← invalid 413
  if individual && atypicalEnergy then return .atypicalEnergyRomania
  if distanceSale then return .distanceSale417
  if !individual || !personal || !within413 q || occasional == some false ||
      ownUseEvidence == some false then return .commercialRomania
  let ok ← requireKnown 41301 occasional
  let own ← requireKnown 41302 ownUseEvidence
  return if ok && own then .acquisitionState else .commercialRomania

abbrev StateId := Nat

inductive Proof412 where
  | completion | actualPlace (state : StateId)
deriving DecidableEq, Repr

inductive InTransit where
  | noIrregularity
  | occurred (state : StateId)
  | detectedOnly (state : StateId)
  | missing (submitted : Option (Day × Proof412))
  | unawareGuarantor (notified : Date) (submitted : Option (Day × Proof412))
deriving DecidableEq, Repr

/-- 412(1)-(9). Return the jurisdiction of release, if any. Subsequent
    identification under (7) uses the start of movement, unlike 419(2). -/
def suspended412 (departure : Date) (dispatch : StateId) (event : InTransit)
    (loss340OrMeterTolerance : Bool) (laterPlace : Option (Day × StateId)) :
    Verdict (Option StateId) := do
  if loss340OrMeterTolerance then return none
  let presumption ← match event with
    | .noIrregularity => return none
    | .occurred state => return some state
    | .detectedOnly state => pure state
    | .missing evidence | .unawareGuarantor _ evidence => do
      let (earliest,limit) ← match event with
        | .unawareGuarantor notice _ =>
          if notice.serial < departure.serial then invalid 412
          else pure (notice.serial,notice.addMonths 1)
        | _ => pure (departure.serial,departure.addMonths 4)
      match evidence with
      | none => pure dispatch
      | some (d,proof) =>
        if d < earliest then return ← invalid 412
        if d ≤ limit then
          match proof with
          | .completion => return none
          | .actualPlace ms => return some ms
        pure dispatch
  match laterPlace with
  | none => return some presumption
  | some (d,ms) =>
    if d < departure.serial then return ← invalid 412
    return some (if d ≤ departure.addMonths 36 then ms else presumption)

inductive Loss418 where
  | none
  | unusable (accidentForceOrAuthorized : Bool)
  | natural (lost commonThreshold : Rat) (reasonableSuspicion : Bool)
deriving DecidableEq, Repr

def lossRelief418 (otherState : Bool) (evidenceAccepted : Option Bool) (loss : Loss418) :
    Verdict Bool := do
  if !otherState then return false
  let qualifies ← match loss with
    | .none => pure false
    | .unusable cause => pure cause
    | .natural v limit suspect =>
      if v < 0 || limit < 0 then invalid 418 else pure (decide (v ≤ limit) && !suspect)
  if !qualifies then return false
  requireKnown 41803 evidenceAccepted

structure CommercialMovement where
  acquired : Date
  leftNotifiedLocation : Day
  destinationState : StateId
  received : Option Day
  onboardUnavailable : Bool
  certifiedSender : Bool
  certifiedRecipient : Bool
  otherRegistrationMissing : Bool
  compliant415 : Bool
  irregularity : Bool
  actualPlace : Option (Day × StateId)
  detectedIn : Option StateId
  loss : Loss418
  lossInAnotherState : Bool
  lossAccepted : Option Bool
deriving DecidableEq, Repr

inductive ExciseDecision where
  | onboardExclusion | provenLossReleaseGuarantee | inTransit
  | certifiedConsignee (destination : StateId) (rateDate : Day)
  | guarantorAndParticipantsJointly (state : StateId) (unregisteredAlsoLiable : Bool)
deriving DecidableEq, Repr

/-- 414, 414^1, 418-419. Apply per consignment or lost portion. -/
def commercial414 (m : CommercialMovement) : Verdict ExciseDecision := do
  if m.acquired.serial > m.leftNotifiedLocation ||
      m.received.any (· < m.leftNotifiedLocation) then return ← invalid 414
  if m.onboardUnavailable then return .onboardExclusion
  let missing := !m.certifiedSender || !m.certifiedRecipient || m.otherRegistrationMissing
  let irregular := missing || !m.compliant415 || m.irregularity ||
      m.actualPlace.isSome || m.detectedIn.isSome
  let relief ← lossRelief418 m.lossInAnotherState m.lossAccepted m.loss
  if relief && !irregular then return .provenLossReleaseGuarantee
  if irregular then
    let place ← match m.actualPlace with
      | some (d,state) =>
        if d < m.leftNotifiedLocation then invalid 419
        else if m.detectedIn.isNone || d ≤ m.acquired.addMonths 36 then pure state
        else requireKnown 41902 m.detectedIn
      | none => requireKnown 41902 m.detectedIn
    return .guarantorAndParticipantsJointly place missing
  match m.received with
  | none => return .inTransit
  | some d => return .certifiedConsignee m.destinationState d

/-- Article 412(7) remits or refunds upon proof of collection in the actual
    state. Unlike Art. 414(7) and 419(4), it does not prescribe a request. -/
def refund412 (departure : Date) (identified : Day) (proofOfCollection : Bool) : Bool :=
  departure.serial ≤ identified && identified ≤ departure.addMonths 36 && proofOfCollection

def exciseRefund (requested destinationChargeEstablished actuallyCollected : Bool) : Bool :=
  requested && destinationChargeEstablished && actuallyCollected

inductive Minor449 where
  | a | b | c | d | e | f | g | h | i | j | k | k1 | l
deriving DecidableEq, Repr
inductive Major449 where
  | a | a1 | b | c | d | e | f | g | g1 | g2 | h | i | j | k | l | m | n
  | o435_3_4 | o435_13_14 | p | p1 | q | r | s | sComma | t | tComma
deriving DecidableEq, Repr
inductive Forfeiture where
  | none | products | proceeds
deriving DecidableEq, Repr
inductive PermitAction where
  | none | maySuspend | mayRevoke
deriving DecidableEq, Repr

structure ExcisePenalty where
  fineLei : Band
  forfeiture : Forfeiture
  vehiclesAndContainers : Bool
  tradingSuspensionMonths : Option Band
  sealProduction : Bool
  dutyDifferenceDue : Bool
  onControlProposal : PermitAction
deriving DecidableEq, Repr

def fine449 (offence : Sum Minor449 Major449) (crime sold trader producer : Bool) :
    Option ExcisePenalty :=
  if crime then none else
  match offence with
  | .inl x =>
    let permit := if x == .j then PermitAction.maySuspend
      else if [Minor449.b,.d,.e].contains x then .mayRevoke else .none
    some ⟨⟨2000,5000⟩,.none,false,none,false,false,permit⟩
  | .inr x =>
    let confiscate := [Major449.b,.f,.g1,.h,.i,.j,.k,.l,.m,.n,.o435_3_4,.sComma,.t,.tComma].contains x
    let goods := if confiscate then (if sold then Forfeiture.proceeds else .products)
      else if x == .p1 then .proceeds else .none
    let suspend := x == .sComma || (trader && [Major449.k,.o435_3_4,.o435_13_14].contains x)
    let permit := if x == .g || x == .m then PermitAction.maySuspend
      else if x == .p1 then .mayRevoke else .none
    some ⟨⟨20000,100000⟩,goods,x == .i || x == .k,if suspend then some ⟨1,3⟩ else none,
      producer && [Major449.g,.m,.r].contains x,x == .a1,permit⟩

def excessDuty449 (oldRate increasedRate excessQuantity : Rat) : Verdict Rat :=
  if oldRate < 0 || increasedRate < oldRate || excessQuantity < 0 then invalid 449
  else .value ((increasedRate-oldRate)*excessQuantity)

/- Title IX. Nominal levels before separate Art. 491 indexation. -/
inductive LocalFee where
  | publicSpaceOrVisit (approvedAmount : Option Rat)
  | infrastructureOrEnvironment (approvedAmount : Option Rat)
  | thermalRehabilitation (ownerContributionAllocated : Bool) (approvedAmount : Option Rat)
  | divorce (increase : Option Rat)
  | planCopy (fee : Option Rat)
deriving DecidableEq, Repr

def fee486 (competentCouncil procedureApproved : Bool) (fee : LocalFee) : Verdict Rat := do
  match fee with
  | .divorce inc =>
    let i ← requireKnown 48604 inc
    if i < 0 || i > 1/2 || (i > 0 && !competentCouncil) then return ← invalid 486
    return 500*(1+i)
  | .planCopy x =>
    let a ← requireKnown 48605 x
    if a < 0 || a > 32 || !competentCouncil then return ← invalid 486
    return a
  | .thermalRehabilitation false _ => return 0
  | .publicSpaceOrVisit x | .infrastructureOrEnvironment x | .thermalRehabilitation true x =>
    if !competentCouncil || !procedureApproved then return 0
    let a ← requireKnown 48603 x
    if a < 0 then return ← invalid 486
    return a

inductive Beneficiary487 where
  | veteranOrEligibleWidow | decree118 | educationOrYouth (economicPremises : Bool)
  | qualifyingTestamentaryFoundation | exclusivelyFreeSocialCare | other
deriving DecidableEq, Repr

def netFee487 (fee : Rat) (p : Beneficiary487) (lawfulCouncilReduction : Option Rat) :
    Verdict Rat := do
  if fee < 0 then return ← invalid 487
  if p == .other || p == .educationOrYouth true || fee == 0 then return fee
  let cut ← requireKnown 487 lawfulCouncilReduction
  if cut < 0 || cut > 1 then return ← invalid 487
  return fee*(1-cut)

/-- Law 137/2026 Arts. 2-3, 6, 8(1)(f), 10. Only the proved certificate
    holder can use this route. Link the land to the very same selected dwelling. -/
inductive Asset137 where
  | home (id : Nat) | attachedLand (dwellingId : Nat)
  | hycomatOrHidramat (id : Nat) | motorTricycle (id : Nat)
  | registrationOfAdaptedCar (id : Nat) | ordinaryCar
deriving DecidableEq, Repr

structure Selection137 where
  home : Option Nat
  adaptedCar : Option Nat
  motorTricycle : Option Nat
  registration : Option Nat
deriving DecidableEq, Repr

def exemption137 (asOf : Day) (certificate excludedArt3 ownedAloneOrWithSpouse : Option Bool)
    (selected : Selection137) (asset : Asset137) : Verdict Bool := do
  if asOf < ymd 2027 1 1 || asset == .ordinaryCar || certificate == some false ||
      excludedArt3 == some true then return false
  let (chosen,id) ← match asset with
    | .home i | .attachedLand i => pure (selected.home,i)
    | .hycomatOrHidramat i => pure (selected.adaptedCar,i)
    | .motorTricycle i => pure (selected.motorTricycle,i)
    | .registrationOfAdaptedCar i => pure (selected.registration,i)
    | .ordinaryCar => return false
  if (← requireKnown 13708 chosen) != id then return false
  let cert ← requireKnown 13706 certificate
  let excluded ← requireKnown 13703 excludedArt3
  match asset with
  | .registrationOfAdaptedCar _ => return cert && !excluded
  | _ => return cert && !excluded && (← requireKnown 13708 ownedAloneOrWithSpouse)

/- OUG 70/2024. The return remains separate from the historical notice.
   OG 22/2025 V suspended 5(8)-(10), 7 and 8 for ordinary VAT, and
   5-8 for cash accounting. OUG 89/2025 XII and OUG 13/2026 IV repeal
   different sets of provisions. The September snapshot is not a January text. -/
structure Prefill where
  transmittedBy : Day
  taxTitle : Bool
  verify : Bool
  reportTechnicalErrors : Bool
deriving DecidableEq, Repr

def prefill3 (registered : Bool) (operation : Day) (returnDue : Date)
    (outageDays : Option Nat) : Verdict (Option Prefill) := do
  if !registered || operation < ymd 2024 7 1 then return none
  if returnDue.serial < operation then return ← invalid 3
  let cutoff := monthDay (returnDue.index+1) 5
  if cutoff < ymd 2024 8 1 then return ← invalid 3
  let extra ← requireKnown 303 outageDays
  return some ⟨cutoff + extra,false,true,true⟩

inductive NoticeRegime where
  | beforeScheme | thresholdOnly | responseAndFine | suspendedCash
  | ordinaryNoticeResponseSuspended | article7Repealed | repealed
deriving DecidableEq, Repr

def noticeRegime (d : Day) (cashVat : Bool) : NoticeRegime :=
  if d ≥ ymd 2026 3 9 then .repealed
  else if d ≥ ymd 2026 1 1 then .article7Repealed
  else if d ≥ ymd 2025 9 1 then
    if cashVat then .suspendedCash else .ordinaryNoticeResponseSuspended
  else if d < ymd 2024 8 1 || (cashVat && d < ymd 2025 8 1) then .beforeScheme
  else if d < ymd 2025 7 1 then .thresholdOnly
  else .responseAndFine

structure Comparison where
  taxColumnRequired : Bool
  taxDifferenceLei : Rat
  valueDifferenceLei : Rat
  percentPoints : Option Rat
  regularization : Bool
  materialErrors : Bool
  insufficientOrUncorrelated : Bool
  ministerExcluded : Bool
  thresholdChangedByOrder : Bool
deriving DecidableEq, Repr

inductive Notice where
  | unavailable | requiredBy (limit : Day) | discretionaryRisk
deriving DecidableEq, Repr

/-- Art. 5(1)-(6),(11). The archive states a percentage test without
    specifying a denominator. The established row percentage is an input. -/
def notice5 (onDay : Day) (cashVat : Bool) (returnDue : Date) (row : Comparison) : Verdict Notice := do
  match noticeRegime onDay cashVat with
  | .beforeScheme | .suspendedCash | .repealed => return .unavailable
  | .article7Repealed => return ← (.blocked (.missing [.historicalText 5 1]) : Verdict Notice)
  | _ => pure ()
  if row.materialErrors || row.insufficientOrUncorrelated || row.ministerExcluded ||
      row.regularization then return .unavailable
  if row.thresholdChangedByOrder then return ← (.blocked (.unresolvedRef 504) : Verdict Notice)
  let diff := if row.taxColumnRequired then row.taxDifferenceLei else row.valueDifferenceLei
  if max diff (-diff) < 5000 then return .discretionaryRisk
  let pct ← requireKnown 501 row.percentPoints
  if pct < 0 then return ← invalid 5
  return if pct ≥ 20 then .requiredBy (monthDay (returnDue.index+1) 5) else .discretionaryRisk

def responseLimit5 (received : Day) (cashVat : Bool) : Verdict (Option Day) :=
  match noticeRegime received cashVat with
  | .responseAndFine => .value (some (received+20))
  | .article7Repealed => .blocked (.missing [.historicalText 5 8])
  | _ => .value none

def historicalFine7 (p : Person) : Band :=
  match p with
  | .large => ⟨5000,10000⟩
  | .medium => ⟨2500,5000⟩
  | _ => ⟨1000,2500⟩

def noticeFine7 (received assessed : Day) (cashVat lawfulNotice responded crime : Bool)
    (p : Person) : Verdict Band := do
  if assessed < received then return ← invalid 7
  if !lawfulNotice || responded || crime || noticeRegime assessed cashVat != .responseAndFine then
    return noFine
  let deadline ← responseLimit5 received cashVat
  return if deadline.any (· < assessed) then historicalFine7 p else noFine

/-- Historical Art. 8(1), declaration-risk indicator. -/
def risk8 (assessment : Day) (cashVat absentOrIncomplete : Bool) : Verdict Bool :=
  match noticeRegime assessment cashVat with
  | .responseAndFine => .value absentOrIncomplete
  | .article7Repealed => .blocked (.missing [.historicalText 8 1])
  | _ => .value false

/-- Historical Art. 8(3) separately identifies risk of an undue refund. -/
def refundRisk8 (assessment : Day) (cashVat noAnswer significant inconclusive
    possibleUndueRefund evasionRisk : Bool) : Verdict Bool :=
  risk8 assessment cashVat (noAnswer ||
    (significant && inconclusive && possibleUndueRefund && evasionRisk))

/- Law 70/2015. Aggregate exact daily amounts per establishment, direction
   and counterparty before testing ceilings. Split-operation bans survive
   a compliant daily total. All amounts in this section are lei. -/
inductive CashExclusion where
  | deposit | eligibleTravel | budgetPayment | payrollWithdrawal | authorizedTransfer | machineDeposit
deriving DecidableEq, Repr

inductive CashChannel where
  | receiptB2B (cashCarrySeller : Bool)
  | paymentB2B (toCashCarry : Bool)
  | advanceSpending
  | individualTrade (instalmentSale : Bool)
  | eventReceipt (approvedLimit : Nat) (communicated : Date)
  | individualFinancing
  | businessRefund (cashCarry : Bool)
  | consumerRefund (declaresNoAccount : Bool)
  | privateTransaction
  | excluded (reason : CashExclusion)
deriving DecidableEq, Repr

structure CashDay where
  onDay : Day
  route : CashChannel
  byPerson : List (Nat × Rat)
  advancesGrantedAgainstPaymentCap : Rat
  splitAboveCeiling : Bool
  crime : Bool
deriving DecidableEq, Repr

structure CashAssessment where
  excess : Rat
  unlawfulSplit : Bool
  fineLei : Verdict Rat
deriving DecidableEq, Repr

def cashFine12 (excess : Rat) : Rat := if excess ≤ 0 then 0 else max 500 (excess/4)

private def limits (d : Day) : CashChannel → Verdict (Option Nat × Option Nat)
  | .receiptB2B cc => .value (some (if cc then 10000 else 5000),none)
  | .paymentB2B cc => .value (if cc then none else some 5000,some 10000)
  | .advanceSpending => .value (some 5000,none)
  | .individualTrade _ => .value (some 10000,none)
  | .eventReceipt cap date =>
    if cap == 0 || d < date.serial then invalid 401
    else if d == date.addMonths 12 then .blocked (.disputed 40103)
    else .value (some (if d < date.addMonths 12 then cap else 10000),none)
  | .individualFinancing => .value (some 0,none)
  | .businessRefund cc => .value (some (if cc then 10000 else 5000),none)
  | .consumerRefund declared => .value (if declared then none else some 10000,none)
  | .privateTransaction => .value (some 50000,none)
  | .excluded _ => .value (none,none)

/-- Each key represents one counterparty, except for Arts. 9-10 where
    it identifies a reversed invoice, refund or private transaction. -/
def dailyCash (f : CashDay) : Verdict CashAssessment := do
  if !(f.byPerson.map Prod.fst).Nodup || f.byPerson.any (fun v => v.2 < 0) ||
      f.advancesGrantedAgainstPaymentCap < 0 then return ← invalid 3
  let (each,total) ← limits f.onDay f.route
  if total.isNone && f.advancesGrantedAgainstPaymentCap > 0 then return ← invalid 3
  let amounts := f.byPerson.map Prod.snd
  let personExcess := match each with
    | none => 0
    | some cap => (amounts.map (fun x => max 0 (x - (cap : Rat)))).sum
  let groupExcess := match total with
    | none => 0
    | some cap => max 0 (amounts.sum + f.advancesGrantedAgainstPaymentCap - (cap : Rat))
  let excess := max personExcess groupExcess
  let split := f.splitAboveCeiling && (match f.route with
    | .individualTrade true | .excluded _ | .advanceSpending
    | .businessRefund _ | .consumerRefund _ => false
    | _ => true)
  let fine : Verdict Rat :=
    if f.crime then .value 0
    else if f.route == .individualFinancing && excess > 0 then .blocked (.unresolvedRef 1203)
    else if split && excess == 0 then .blocked (.disputed 1201)
    else .value (cashFine12 excess)
  return ⟨excess,split,fine⟩

/-- ICCJ HP 51/2026 (22 May). Each list groups receipts and repayments
    under one established resolution, even across multiple dates. -/
def financingFines (adjudication : Day) (byResolution : List (List Rat)) (crime : Bool) :
    Verdict (List Rat) :=
  if crime then .value []
  else if byResolution.any (fun xs => xs.isEmpty || xs.any (· ≤ 0)) then invalid 1203
  else if adjudication < ymd 2026 5 22 && byResolution.any (fun xs => xs.length > 1) then
    .blocked (.disputed 1203)
  else .value (byResolution.map (fun xs => cashFine12 xs.sum))

structure Till where
  cap : Nat
  toDeposit : Rat
  depositBy : Option Day
  exceptionalThrough : Option Day
deriving DecidableEq, Repr

def till4_2 (cal : Calendar) (close : Day) (largeRetail : Bool) (balance : Rat)
    (eligiblePersonnelOrIndividual : Option (Day × Rat)) : Verdict Till := do
  if balance < 0 then return ← invalid 402
  let cap : Nat := if largeRetail then 500000 else 50000
  let (allowed,through) ← match eligiblePersonnelOrIndividual with
    | none => pure ((0 : Rat),(none : Option Day))
    | some (scheduled,held) => do
      if held < 0 || held > balance then return ← invalid 402
      let last ← addWorking cal scheduled 3
      pure (if scheduled ≤ close && close ≤ last then held else 0,some last)
  let excess := max 0 (balance - allowed - (cap : Rat))
  let due ← if excess > 0 then do pure (some (← addWorking cal close 2)) else pure none
  return ⟨cap,excess,due,through⟩

def tillFine (t : Till) (assessed : Day) (depositedByLimit : Rat) (crime : Bool) : Verdict Rat :=
  if depositedByLimit < 0 then invalid 402
  else if crime || !t.depositBy.any (· < assessed) then .value 0
  else .value (cashFine12 (t.toDeposit - depositedByLimit))

/-- Law 239/2025. Existing active legal persons must hold a domestic payment
    or Treasury account. A newly formed legal person gets 60 working days. -/
def paymentAccount (cal : Calendar) (formed asOf : Day) (legalPerson active : Bool)
    (firstQualifiedAccount : Option Day) (holdsContinuously : Option Bool) : Verdict Band := do
  if asOf < formed || firstQualifiedAccount.any (fun d => d < formed || d > asOf) then
    return ← invalid 101
  let start := ymd 2026 1 1
  if asOf < start || !legalPerson || !active then return noFine
  let newEntity := formed ≥ start
  let due ← if newEntity then addWorking cal formed 60 else pure start
  let violation : Band := ⟨3000,10000⟩
  match firstQualifiedAccount with
  | none => return if (newEntity && asOf ≤ due) then noFine else violation
  | some d =>
    if d > due then return violation
    return if ← requireKnown 103 holdsContinuously then noFine else violation

/-- Article 1(2)-(3). Financial institutions are excluded for licensed
    operations. Article 11 separately regulates financial institutions. -/
inductive CashActor where
  | ordinary | treasury | financial (specificAuthorizedOperation : Bool) | gambling
deriving DecidableEq, Repr

def chapterApplies : CashActor → Bool
  | .ordinary | .financial false => true
  | _ => false

def cashInLei (foreignAmount : Rat) (bnrRateOnOperationDay : Option Rat) : Verdict Rat := do
  let fx ← requireKnown 10103 bnrRateOnOperationDay
  if foreignAmount < 0 || fx ≤ 0 then return ← invalid 1
  return foreignAmount*fx

def cashReview (actor : CashActor) (f : CashDay) : Verdict CashAssessment :=
  if chapterApplies actor then dailyCash f else .value ⟨0,false,.value 0⟩

/-- Art. 12(2). Art. 6 cash incentives, Art. 11(1)-(4) cash release,
    splitting requests and transfers without the requisite documents. -/
def cashFixedFine (art6 art11 : Bool) : Band :=
  if art6 || art11 then ⟨15000,20000⟩ else noFine

/- OUG 28/1999. A card exception from handing over paper does not remove
   the register obligation. Handle Art. 2 exclusions before the payment test. -/
inductive Payment where
  | cashOrMixed | cashSubstitute | cardOnly | transfer
deriving DecidableEq, Repr

inductive Outlet where
  | standard | taxi | unattendedWithPrinter | unattendedPrinterlessNonEnergy | cardOnlyVending
deriving DecidableEq, Repr

structure ReceiptDuties where
  registerRequired : Bool
  paperMandatory : Bool
  printOnRequestPermitted : Bool
  invoiceOnRequest : Bool
  manualReceipt : Bool
  specialLedger : Bool
  notifyService : Bool
deriving DecidableEq, Repr

def receipt1 (d : Day) (retailOrPublicService exemptArt2 receiptArt2_1 : Bool)
    (mode : Payment) (outlet : Outlet) (broken : Bool) : Verdict ReceiptDuties := do
  let cash := mode == .cashOrMixed
  if !retailOrPublicService || exemptArt2 || mode == .transfer then
    return ⟨false,false,false,false,retailOrPublicService && exemptArt2 && receiptArt2_1 && cash,false,false⟩
  if outlet == .cardOnlyVending then
    if mode != .cardOnly then return ← invalid 3
    if d < ymd 2024 12 26 then
      return ← (.blocked (.missing [.historicalText 3 203]) : Verdict ReceiptDuties)
    return ⟨false,false,false,false,false,false,false⟩
  let printer := outlet != .unattendedPrinterlessNonEnergy
  if broken then return ⟨true,false,false,true,true,outlet == .standard,true⟩
  let card := mode == .cardOnly
  if card && d < ymd 2024 12 26 then
    return ← (.blocked (.missing [.historicalText 1 201]) : Verdict ReceiptDuties)
  return ⟨true,printer && !card,printer && card,true,false,false,false⟩

/-- Only the beneficiary identifier, receipt number and Art. 4(2^1) QR data.
    OUG 125/2024 II, OUG 68/2025 IV, extended by OUG 43/2026 III. -/
def suspendedReceiptFields (d : Day) : Bool :=
  (ymd 2024 10 25 ≤ d && d < ymd 2025 9 1) ||
  (ymd 2025 12 8 ≤ d && d < ymd 2026 10 30) ||
  (ymd 2026 10 30 ≤ d && d ≤ ymd 2027 10 31)

inductive RegisterOffence where
  | noRegister | noConnection | receiptFieldsOnly | otherReceiptDefect
  | electronicRegisterDeadline | continuedAfterSuspension
  | i_sComma_v_jj | o_p_u_bb | j | k_n_r | s | tComma | a | l_m_x_y_z | individualG
deriving DecidableEq, Repr

inductive Confiscate where
  | nothing | unjustified | receipts | income
deriving DecidableEq, Repr

structure RegisterPenalty where
  band : Band
  confiscate : Confiscate
  stopUntilEquippedAndPaid : Bool
  suspendedRule : Bool
deriving DecidableEq, Repr

def registerFine11 (d : Day) (offence : RegisterOffence) (lastSameClass : Option Date)
    (crime qualifyingVendingContract : Bool) : Verdict RegisterPenalty := do
  if crime then return ⟨noFine,.nothing,false,false⟩
  if lastSameClass.any (fun x => x.serial > d) then return ← invalid 11
  let repeatWithinYear := lastSameClass.any (fun x => d ≤ x.addMonths 12)
  if (offence == .noConnection && ymd 2020 10 26 ≤ d && d ≤ ymd 2021 12 31) ||
      (offence == .receiptFieldsOnly && suspendedReceiptFields d) ||
      (offence == .electronicRegisterDeadline && qualifyingVendingContract &&
       ymd 2024 10 25 ≤ d && d ≤ ymd 2024 12 31) then
    return ⟨noFine,.nothing,false,true⟩
  let band : Band := match offence with
    | .i_sComma_v_jj => if repeatWithinYear then ⟨6000,8000⟩ else ⟨2000,4000⟩
    | .o_p_u_bb => if repeatWithinYear then ⟨8000,10000⟩ else ⟨4000,6000⟩
    | .j => if repeatWithinYear then ⟨40000,50000⟩ else ⟨20000,30000⟩
    | .noRegister | .continuedAfterSuspension | .tComma => ⟨10000,20000⟩
    | .receiptFieldsOnly | .otherReceiptDefect => ⟨2000,4000⟩
    | .electronicRegisterDeadline | .noConnection | .a | .l_m_x_y_z => ⟨8000,10000⟩
    | .k_n_r => ⟨30000,50000⟩
    | .s => ⟨5000,15000⟩
    | .individualG => ⟨1000,2000⟩
  let take := match offence with
    | .noRegister | .electronicRegisterDeadline => Confiscate.unjustified
    | .continuedAfterSuspension => .receipts
    | .a | .tComma => .income
    | _ => .nothing
  return ⟨band,take,offence == .noRegister || offence == .electronicRegisterDeadline,false⟩

def connection3_1 (asOf : Day) (required : Bool) (activation : Option Day) (connected : Bool) :
    Verdict Band := do
  if !required || connected then return noFine
  if asOf < (← requireKnown 30105 activation) then return noFine
  return (← registerFine11 asOf .noConnection none false false).band

/-- 11(1)(e). The first tier expressly includes 300 and the middle tier
    includes 1,000. Compare to the recorded turnover without division. -/
def cashMatrix (unjustified recorded : Rat) : Verdict Nat :=
  if unjustified < 0 || recorded < 0 then invalid 11
  else if unjustified == 0 then .value 0
  else
    let small := decide (100*unjustified ≤ 3*recorded)
    .value (if unjustified ≤ 300 then (if small then 2000 else 5000)
      else if unjustified ≤ 1000 then (if small then 6000 else 12000)
      else if small then 15000 else 30000)

structure MatrixPenalty where
  fineLei : Nat
  confiscatedLei : Rat
  stopDays : Nat
  extraForRelease : Rat
deriving DecidableEq, Repr

/-- 11(5)-(8). Prior sanctions are for the matrix category only. Each
    record carries commission and sanction dates. Same-day order must be established. -/
def matrixPenalty (today : Day) (history : List (Date × Date))
    (unjustified recorded : Rat) (crime : Bool) : Verdict MatrixPenalty := do
  if crime || unjustified == 0 then return ⟨0,0,0,0⟩
  if history.any (fun (act,sanction) => act.serial > sanction.serial || sanction.serial > today) then
    return ← invalid 11
  let base ← cashMatrix unjustified recorded
  let recent := history.filter (fun (act,_) => today ≤ act.addMonths 12)
  let repeated := history.any (fun (_,sanction) => today ≤ sanction.addMonths 12)
  let aggravated := recent.length ≥ 2
  let fine := base * (if aggravated then 3 else if repeated then 2 else 1)
  return ⟨fine,unjustified,if aggravated then 15 else 0,
    if aggravated then 5*((fine : Rat)+unjustified) else 0⟩

def earlyReleaseHour (penalty : MatrixPenalty) (paid : Rat) (proofReceivedHour : Int) :
    Option Int :=
  if penalty.stopDays > 0 && paid ≥ penalty.fineLei + penalty.extraForRelease then
    some (proofReceivedHour+24) else none

/- OMFP 1802/2014 pts 9, 10, 12, 13 and 563, as amended by OMF 4164/2024.
   Test each boundary over the preceding and current financial years. -/
structure Figures where
  assets : Rat
  netTurnover : Rat
  averageStaff : Rat
deriving DecidableEq, Repr

def Figures.valid (f : Figures) : Bool :=
  0 ≤ f.assets && 0 ≤ f.netTurnover && 0 ≤ f.averageStaff

def exceedsTwo (f limits : Figures) : Bool :=
  let a := decide (f.assets > limits.assets)
  let b := decide (f.netTurnover > limits.netTurnover)
  let c := decide (f.averageStaff > limits.averageStaff)
  (a && b) || (a && c) || (b && c)

def microLimit : Figures := ⟨2250000,4500000,10⟩
def smallLimit : Figures := ⟨25000000,50000000,50⟩
def auditLimit : Figures := ⟨16000000,32000000,50⟩
def groupLimit : Figures := ⟨125000000,250000000,250⟩

inductive Size where
  | micro | small | mediumLarge
deriving DecidableEq, Repr

def annualSize (f : Figures) : Size :=
  if !exceedsTwo f microLimit then .micro
  else if !exceedsTwo f smallLimit then .small else .mediumLarge

def twoYears (old : Bool) (prior current limits : Figures) : Bool :=
  let a := exceedsTwo prior limits
  let b := exceedsTwo current limits
  if a == b then b else old

structure AccountingStatus where
  size : Size
  auditByThreshold : Bool
  statutoryAudit : Bool
deriving DecidableEq, Repr

def accountingStatus (prior current : Figures) (previous : Size)
    (previousAuditByThreshold nationalStateOrAutonomous : Bool) : Verdict AccountingStatus :=
  if !prior.valid || !current.valid then invalid 9
  else
    let overMicro := twoYears (previous != .micro) prior current microLimit
    let overSmall := twoYears (previous == .mediumLarge) prior current smallLimit
    let size := if overSmall then Size.mediumLarge else if overMicro then .small else .micro
    let test := twoYears previousAuditByThreshold prior current auditLimit
    .value ⟨size,test,nationalStateOrAutonomous || size == .mediumLarge || test⟩

/-- The first crossing of the group limits triggers consolidation immediately.
    After that first crossing, the two-year test controls changes. -/
def consolidation12 (neverPreviouslyExceeded : Bool) (previous : Option (Bool × Figures))
    (current : Figures) : Verdict Bool := do
  if !current.valid then return ← invalid 10
  if neverPreviouslyExceeded then return exceedsTwo current groupLimit
  let (wasLarge,prior) ← requireKnown 1203 previous
  if !prior.valid then return ← invalid 10
  return twoYears wasLarge prior current groupLimit

/- Law 82/1991 Arts. 28, 36, 37, 41-42. -/
def interim28 (priorTurnoverLei euroInLei : Rat) (ministerRequires : Bool) : Verdict Bool :=
  if euroInLei ≤ 0 || priorTurnoverLei < 0 then invalid 28
  else .value (ministerRequires && priorTurnoverLei > 1000000 * euroInLei)

inductive ReportingEntity where
  | law31Company | nationalCompany | autonomous | nationalResearch
  | foreignBranch (parentInEEA : Bool)
  | otherLegal
deriving DecidableEq, Repr

/-- Art. 36(1). The EEA branch carve-out does not create legal personality. -/
def annualGroupA : ReportingEntity → Verdict Bool
  | .foreignBranch true => .blocked (.outOfScope 3601)
  | .otherLegal => .value false
  | _ => .value true

inductive Statements where
  | annual (companyGroupA modified : Bool)
  | inactivitySinceFormation
  | liquidation
  | consolidated (approved : Day)
  | annualReport37
  | publicSector (primaryCentral secondaryOrLocal annual : Bool)
  | individualPublicForms (annual : Bool)
deriving DecidableEq, Repr

def rawFiling36 (close : Date) : Statements → Verdict Day
  | .annual a true => .value (close.serial + if a then 150 else 120)
  | .annual a false =>
    if close.month != 12 || close.day != 31 then invalid 36
    else .value (if a then ymd (close.year+1) 5 31 else ymd (close.year+1) 4 30)
  | .inactivitySinceFormation => .value (close.serial+60)
  | .liquidation =>
    if close.month != 12 || close.day != 31 then invalid 36 else .value (close.serial+90)
  | .consolidated approved =>
    if approved < close.serial then invalid 36
    else .value (min (approved+15) (close.addMonths 8))
  | .annualReport37 => .value (ymd (close.year+1) 5 31)
  | .publicSector primary secondary annual =>
    if primary && secondary then invalid 36
    else .value (close.serial + (if primary then 40 else if secondary then 30 else 20) +
        (if annual then 10 else 0))
  | .individualPublicForms annual =>
    .value (monthDay (close.index+1) (if annual then 30 else 20))

def filing36 (cal : Calendar) (close : Date) (category : Statements) : Verdict Day := do
  let raw ← rawFiling36 close category
  match category with
  | .annual .. | .annualReport37 => roll cal raw
  | _ => return raw

def late42 (specialReport2e1 : Bool) (workingDays : Nat) : Band :=
  if workingDays == 0 then noFine
  else if specialReport2e1 then
    if workingDays ≤ 15 then ⟨1000,3000⟩ else if workingDays ≤ 30 then ⟨2000,4000⟩ else ⟨3000,5000⟩
  else if workingDays ≤ 15 then ⟨300,1000⟩ else if workingDays ≤ 30 then ⟨1000,3000⟩ else ⟨1500,4500⟩

inductive Breach41 where
  | p1 | p2a | p2bc | p2d | preparationSignature | late (special2e1 : Bool) (days : Nat)
  | publicReports | inactivityNotice | p3 | p4 | p4_1 | p5 | p6 | missingAudit | nonFiling | p9
deriving DecidableEq, Repr

def accountingFine42 : Breach41 → Band
  | .p1 | .p2bc => ⟨2000,20000⟩
  | .p2a => ⟨4000,10000⟩
  | .p2d => ⟨3000,20000⟩
  | .preparationSignature => ⟨2000,3000⟩
  | .late special days => late42 special days
  | .publicReports => ⟨3000,6000⟩
  | .inactivityNotice => ⟨1000,1500⟩
  | .p3 => ⟨1000,3000⟩
  | .p4 => ⟨2000,10000⟩
  | .p4_1 => ⟨20000,30000⟩
  | .p5 => ⟨1000,5000⟩
  | .p6 => ⟨10000,30000⟩
  | .missingAudit => ⟨30000,40000⟩
  | .nonFiling => ⟨2000,5000⟩
  | .p9 => ⟨1000,10000⟩

def annualFine (cal : Calendar) (close : Date) (a modified : Bool) (asOf : Day)
    (filed : Option Day) : Verdict Band := do
  let limit ← filing36 cal close (.annual a modified)
  if asOf ≤ limit then return noFine
  match filed with
  | none => return accountingFine42 .nonFiling
  | some d =>
    if d < close.serial || d > asOf then return ← invalid 41
    return late42 false (← workingDelay cal limit d)

/- Law 448/2006 Art. 78(2)-(6), Law 153/2025 from 20 October 2025.
   Separate the 50-person entry test from the percentage base. No payroll
   rounding is inferred for vacancies or the two monthly components. -/
inductive ProtectedSource where
  | ownWork (authorized partnership disabledWorkers : Bool)
  | organizationResale (authorized organizationUnit partnership otherAuthorizedOwnWork : Bool)
      (integrationProfitPercent : Rat) (annualReport : Bool)
deriving DecidableEq, Repr

def eligiblePurchase78 (d : Day) : ProtectedSource → Verdict Bool
  | .ownWork unit agreement labor => .value (unit && agreement && labor)
  | .organizationResale unit organization agreement labor percent report =>
    if d < ymd 2025 10 20 then .blocked (.missing [.historicalText 78 402])
    else if percent < 0 || percent > 100 then invalid 78
    else .value (unit && organization && agreement && labor && percent ≥ 75 && report)

inductive QuotaOption where
  | fullBudget
  | mixed (budgetPayment purchases : Rat) (source : Option ProtectedSource)
deriving DecidableEq, Repr

structure Employer where
  total : Nat
  personalAssistants : Nat
  eligibleDisabledStaff : Rat
  nationalDefenseOrderOrSecurity : Bool
  publicEntity : Bool
  minimumWage : Rat
deriving DecidableEq, Repr

structure Quota where
  covered : Bool
  required : Rat
  vacancies : Rat
  monthlyBudget : Rat
  protectedPurchases : Rat
  writtenNgoRequestAndEvidence : Bool
  annualReportDue : Option Day
  exclusivePublicRecruitment : Bool
deriving DecidableEq, Repr

def quota78 (period : Date) (e : Employer) (choice : QuotaOption) : Verdict Quota := do
  if period.serial < ymd 2025 1 1 then
    return ← (.blocked (.missing [.historicalText 78 202]) : Verdict Quota)
  if e.nationalDefenseOrderOrSecurity && !e.publicEntity then return ← invalid 78
  if e.personalAssistants > e.total || e.eligibleDisabledStaff < 0 ||
      e.eligibleDisabledStaff > ((e.total - e.personalAssistants : Nat) : Rat) then
    return ← invalid 78
  if e.total < 50 || e.nationalDefenseOrderOrSecurity then
    return ⟨false,0,0,0,0,false,none,false⟩
  let required := ((e.total - e.personalAssistants : Nat) : Rat) * 4 / 100
  let gap := max 0 (required - e.eligibleDisabledStaff)
  let gross := gap * e.minimumWage
  if gap > 0 && e.minimumWage ≤ 0 then return ← invalid 78
  let report := some (ymd (period.year+1) 1 31)
  if gap == 0 then return ⟨true,required,0,0,0,true,report,e.publicEntity⟩
  match choice with
  | .fullBudget => return ⟨true,required,gap,gross,0,true,report,e.publicEntity⟩
  | .mixed payment purchases source =>
    let difference := gross - payment
    if 2*payment < gross || difference < 0 || purchases < difference then return ← invalid 78
    if difference > 0 then
      let seller ← requireKnown 7803 source
      if !(← eligiblePurchase78 period.serial seller) then return ← invalid 78
    return ⟨true,required,gap,payment,difference,true,report,e.publicEntity⟩

/- OG 2/2001. Caps constrain the general rule, not a sector-specific derogation.
   The time bar for imposition and the communication bar are independent of
   CPF 215 collection after an enforceable title. -/
inductive Instrument where
  | statuteOrOrdinance | government | countyOrBucharestGeneral | localOrSector
deriving DecidableEq, Repr

def bounds8 (d : Day) (act : Instrument) : Verdict Band :=
  match act with
  | .statuteOrOrdinance => .value ⟨25,100000⟩
  | .government => .value ⟨25,50000⟩
  | .countyOrBucharestGeneral | .localOrSector =>
    if d < ymd 2026 3 27 then .blocked (.missing [.historicalText 8 2])
    else .value ⟨25,if act == .countyOrBucharestGeneral then 10000 else 5000⟩

def generalBandValid (d : Day) (act : Instrument) (b : Band) : Verdict Bool := do
  let limits ← bounds8 d act
  return limits.low ≤ b.low && b.low ≤ b.high && b.high ≤ limits.high

inductive FineBudget where
  | state | local
deriving DecidableEq, Repr

def fineBudget8 (individual domesticDomicileOrSeat localAuthority roadTraffic : Bool) : FineBudget :=
  if domesticDomicileOrSeat && (individual || localAuthority || roadTraffic) then .local else .state

inductive OffenceDate where
  | single (committed : Date)
  | continuing (began : Date) (ceased : Option Date)
deriving DecidableEq, Repr

structure CriminalReferral where
  referred : Day
  returned : Day
  actOrFindingAnchor : Date
deriving DecidableEq, Repr

/-- Art. 13. A timely criminal referral pauses the six months subject to
    the one-year long stop. A special statute supplies its own outer limit. -/
def impositionLimit13 (act : OffenceDate) (referral : Option CriminalReferral)
    (specialLimit : Option Day) : Verdict (Option Day) := do
  let anchor ← match act with
    | .single d => pure d
    | .continuing _ none => return none
    | .continuing start (some stop) =>
      if stop.serial < start.serial then invalid 13 else pure stop
  if let some d := specialLimit then
    if d < anchor.serial then return ← invalid 13
    return some d
  let normal := anchor.addMonths 6
  match referral with
  | none => return some normal
  | some p =>
    if p.returned < p.referred || p.referred < anchor.serial ||
        p.actOrFindingAnchor.serial > p.returned then return ← invalid 13
    if p.referred > normal then return some normal
    return some (min (normal + (p.returned - p.referred)) (p.actOrFindingAnchor.addMonths 12))

inductive Service where
  | delivered (date : Day)
  | postalAcknowledgement (date : Day)
  | recordedRefusal (date : Day)
  | posted (date : Day) (witness audiovisual : Bool)
  | notYet
deriving DecidableEq, Repr

def serviceDate : Service → Option Day
  | .delivered d | .postalAcknowledgement d | .recordedRefusal d => some d
  | .posted d witness video => if witness || video then some d else none
  | .notYet => none

inductive Enforcement where
  | awaitingService (untilDay : Day)
  | barred | served (day : Day)
deriving DecidableEq, Repr

def execution14 (imposed : Date) (notice : Service) (asOf : Day) : Verdict Enforcement :=
  let last := imposed.addMonths 2
  if asOf < imposed.serial then invalid 14
  else match serviceDate notice with
    | none => .value (if asOf > last then .barred else .awaitingService last)
    | some d => if d < imposed.serial || d > asOf then invalid 14
      else .value (if d > last then .barred else .served d)

inductive PaymentRule where
  | general | urbanism | unauthorizedOrNonconformingWorks | sectorExcluded
deriving DecidableEq, Repr

/-- Art. 28(1^1) changes the basis in eligible construction and urbanism
    cases. The unauthorized-work exception does not itself grant a discount. -/
def reduced28 (rule : PaymentRule) (band : Band) (imposed : Nat) (served paid : Day) :
    Verdict (Option Rat) :=
  if paid < served || imposed < band.low || imposed > band.high || band.low == 0 then invalid 28
  else if paid > served+15 || rule == .sectorExcluded then .value none
  else if served ≥ ymd 2026 3 27 && rule == .unauthorizedOrNonconformingWorks then
    .blocked (.unresolvedRef 280101)
  else
    let base := if served ≥ ymd 2026 3 27 && rule == .urbanism then imposed else band.low
    .value (some ((base : Rat)/2))

/-- Arts. 10(2) and 29. Same report and same offender, ordinary fines only. -/
def cumulativeOG2 (rows : List (Band × Nat)) : Verdict (Nat × Rat) :=
  if rows.isEmpty || rows.any (fun (b,a) => b.low == 0 || a < b.low || a > b.high) then invalid 10
  else
    let top := (rows.map (fun p => p.1.high)).max?.getD 0
    let minima := (rows.map (fun p => p.1.low)).sum
    .value (min (rows.map Prod.snd).sum (2*top),min ((minima : Rat)/2) (top : Rat))

inductive Appellant where
  | offender | injured | thirdPartyOwner
deriving DecidableEq, Repr
inductive Challenge where
  | entireReport | damages | confiscation
deriving DecidableEq, Repr

def appeal31 (party : Appellant) (object : Challenge) (served filed : Day) : Bool :=
  served ≤ filed && filed ≤ served+15 && (party == .offender ||
    (party == .injured && object == .damages) ||
    (party == .thirdPartyOwner && object == .confiscation))

structure ContraventionDates where
  impositionLimit : Option Day
  barredAtImposition : Bool
  execution : Enforcement
  nominalFifteenDayLimit : Option Day
deriving DecidableEq, Repr

def procedureOG2 (act : OffenceDate) (referral : Option CriminalReferral)
    (specialLimit : Option Day) (imposed : Date) (notice : Service) (asOf : Day) :
    Verdict ContraventionDates := do
  let began := match act with
    | .single d | .continuing d _ => d.serial
  if imposed.serial < began || imposed.serial > asOf then return ← invalid 13
  let last ← impositionLimit13 act referral specialLimit
  let barred := last.any (· < imposed.serial)
  let effect ← execution14 imposed notice asOf
  return ⟨last,barred,if barred then .barred else effect,(serviceDate notice).map (· + 15)⟩

/- Sector interactions. Law 296/2023 LVIII is reproduced in the notes to
   Law 70 Art. 14, OUG 28 Art. 12 and Law 82 Art. 42. The exclusion concerns
   OG 2 Art. 28(1). It leaves the nominal Art. 31 appeal period intact. -/
inductive Sector where
  | cpf | fiscalCode | cash | register | accounting | otherGeneral | urbanism | unauthorizedWorks
deriving DecidableEq, Repr

def Sector.paymentRule : Sector → PaymentRule
  | .cpf | .fiscalCode | .cash | .register | .accounting => .sectorExcluded
  | .otherGeneral => .general
  | .urbanism => .urbanism
  | .unauthorizedWorks => .unauthorizedOrNonconformingWorks

/-- 2026 sector routing. This checks only the general 15-day facility.
    The separate 48-hour text of OUG 28 Art. 12(3) has its own references. -/
def sectorPayment (sector : Sector) (band : Band) (imposed : Nat) (served paid : Day) :
    Verdict (Option Rat) :=
  if served < ymd 2026 1 1 then .blocked (.outOfScope 28)
  else reduced28 sector.paymentRule band imposed served paid

/-- CPF 339(1)-(2) displaces the six-month imposition period for the CPF title.
    Apply to a discrete act. Execution and subsequent collection have other clocks. -/
def sectorImposition (sector : Sector) (committed : Date) : Day :=
  committed.addMonths (if sector == .cpf then 60 else 6)

/-- Under CPF 339(3)-(4), neither the general ceiling nor the aggregate
    double-maximum rule cuts these per-account or crypto bands. -/
def outsideGeneralCaps339 : Breach336 → Bool
  | .tComma _ | .tComma1 _ | .ii _ | .kk_ll_oo => true
  | _ => false

/-- One report for one offender. Each amount includes all units of its breach. -/
def aggregate336 (items : List (Breach336 × Nat)) (p : Person) (association : Bool)
    (assessed : Day) : Verdict Nat := do
  let mut exempt := 0
  let mut ordinary := 0
  let mut maximum := 0
  for (breach,imposed) in items do
    let fine ← fine336 breach p association assessed
    if imposed < fine.total.low || imposed > fine.total.high then return ← invalid 336
    if outsideGeneralCaps339 breach then
      exempt := exempt + imposed
    else
      maximum := max maximum fine.band.high
      ordinary := ordinary + imposed
  return exempt + min ordinary (2*maximum)

/-- Art. 450(1)-(2). The additional enforcement bodies are restricted to
    Art. 449(2)(k). Permit action remains with the competent authority. -/
inductive ExciseOfficer where
  | customsOrTax | policeOrBorderPolice | gendarmerie | localPolice
deriving DecidableEq, Repr

def canAssess450 (officer : ExciseOfficer) (offence : Sum Minor449 Major449) : Bool :=
  officer == .customsOrTax || offence == .inr .k

/-- OG 2 Art. 32(3) with the OUG 28 Art. 12(4) exception for c, d, e and cc.
    The input is an otherwise valid, timely offender challenge. -/
def amefAppealStaysExecution (case : Sum RegisterOffence MatrixPenalty) : Bool :=
  match case with
  | .inr _ | .inl .noRegister | .inl .electronicRegisterDeadline => false
  | _ => true

/- Executable boundary checks. Synthetic calendar with a single closure,
   so the tests do not prescribe a national holiday schedule. -/
namespace Checks

private def cal : Calendar := ⟨ymd 2015 1 1,ymd 2045 12 31,[ymd 2026 6 1],[]⟩
private def dec : Date := ⟨2025,12,31,by decide⟩
private def jan : Date := ⟨2026,1,1,by decide⟩
private def janEnd : Date := ⟨2026,1,31,by decide⟩
private def feb : Date := ⟨2026,2,1,by decide⟩
private def end26 : Date := ⟨2026,12,31,by decide⟩

theorem proceduralLimits :
    changeLimit 10 (.minister true true true 9) = .value 9 ∧
    currentCodeTerm (ymd 2015 12 31) = .blocked (.missing [.historicalText 347 1]) ∧
    coveredDays [(14,22),(10,20),(22,24)] = 14 ∧
    refundDeadline168 cal .elapsed (.requested ⟨jan.serial,none,[],[]⟩) =
      .value (ymd 2026 2 16) := by decide +kernel

theorem inspectionClock :
    resolveRequest77 cal .elapsed
      ⟨jan.serial,some jan.serial,[⟨.foreignTaxAuthority,jan,janEnd.serial⟩],
        [(jan.serial+10,jan.serial+11)]⟩ =
      .value ⟨ymd 2026 4 2,some (ymd 2026 1 6),false⟩ := by decide +kernel

theorem protectionPeriod :
    forceMajeure78 cal .elapsed jan.serial janEnd.serial (ymd 2026 4 2)
      true janEnd.serial feb.serial =
      .value ⟨ymd 2026 2 2,some (ymd 2026 4 2),true⟩ := by decide +kernel

theorem validationCutoff :
    filing103 cal jan (.portal jan.serial false true (some janEnd.serial)) =
      .value ⟨some jan.serial,none⟩ ∧
    filing103 cal jan (.portal jan.serial false true (some feb.serial)) =
      .value ⟨some feb.serial,none⟩ ∧
    correction105 (.assessment true true false false false false) = .ignoredDuringInspection ∧
    correction105 (.assessment true false true false true true) = .rectifying := by decide +kernel

theorem distinctOrigins :
    prescription cal (.assess 2020) [] =
      .value ⟨ymd 2021 7 1,ymd 2021 7 1,ymd 2026 7 1,ymd 2026 7 1,false⟩ ∧
    prescription cal (.refund 2020) [] =
      .value ⟨ymd 2021 1 1,ymd 2021 1 1,jan.serial,jan.serial,false⟩ := by decide +kernel

theorem firstSummonsOnly :
    prescription cal (.collect 2020)
      [.reset ⟨2024,3,10,by decide⟩ .summons,.reset ⟨2022,3,10,by decide⟩ .summons] =
      .value ⟨ymd 2021 1 1,ymd 2022 3 10,ymd 2027 3 10,ymd 2027 3 10,true⟩ := by decide +kernel

theorem offsetAtMaturity :
    compensate167 cal .elapsed
      ⟨200,.vatReturn dec.serial 100,true,some dec.serial,jan.serial,10,30,[40,80],jan.serial⟩ =
      .value ⟨some jan.serial,some (ymd 2026 1 8),10,30,[20,40],0⟩ := by decide +kernel

theorem separateRecoveryRoutes :
    withholding170 true false true true = .payerRegularization false true ∧
    withholding170 true true false false = .centralAuthority ∧
    dividend170_1 9 10 true (some 10) none = .value .premature ∧
    dividend170_1 10 10 false none (some 10) = .value .dividendRegularization := by decide +kernel

theorem rateAndBase :
    centralCosts cal .principal 10000 0 (.ordinary 10) false = .value ⟨20,10,0⟩ ∧
    centralCosts cal .fine 10000 0 (.ordinary 10) false = .value ⟨0,0,0⟩ ∧
    local183 10000 dec feb = 200 ∧
    restitution182 cal false 10000 (.ordinary jan) ⟨2026,1,11,by decide⟩
      (some janEnd.serial) = .value 20 := by decide +kernel

theorem dacBoundaries :
    dac6Window .intermediary (some 14) (some 11) (some 10) = .value (10,39) ∧
    dac6Window .relevantTaxpayer none none (some 10) = .value (11,40) ∧
    dacDeadline cal (.arrangementExchange jan) = .value (.byDay (ymd 2026 4 30)) ∧
    dacDeadline cal (.platformExchange jan.serial end26) = .value (.byDay (ymd 2027 2 28)) ∧
    dacDeadline cal (.cryptoExchange jan.serial end26) = .value (.byDay (ymd 2027 9 30)) := by
  decide +kernel

theorem reportingDistinctions :
    individualRuling cal janEnd (some 1500000) false false = .value .inapplicable ∧
    individualRuling cal janEnd (some 1500001) false false =
      .value (.promptly (some (ymd 2026 9 30))) ∧
    dacDeadline cal .platformCorrection = .value .noFixedDay ∧
    dacDeadline cal (.cryptoCorrection 10) = .value (.byDay 40) ∧
    dacDeadline cal (.cryptoRegistration 10 true false) = .value .inapplicable ∧
    dacDeadline cal (.missingParentReturn 5) = .value (.byDay 95) := by decide +kernel

theorem topUpFirstExchange :
    topUpExchange .normal (ymd 2024 1 1) (ymd 2024 1 1) (ymd 2026 6 30) (ymd 2026 6 15) =
      .value (some (ymd 2026 12 1,ymd 2026 12 27)) := by decide +kernel

theorem specialFines :
    fine336 (.o_p 50000) .medium false 0 = .value ⟨⟨4000,6000⟩,1,.none,.fiscal,false⟩ ∧
    fine336 (.o_p 50001) .medium false 0 = .value ⟨⟨12000,14000⟩,1,.none,.fiscal,false⟩ ∧
    fine336 .z2 .individual false 0 = .value ⟨⟨1000,5000⟩,1,.none,.localDesignee,false⟩ ∧
    fine337 false (.inaccurate true true false) = ⟨500,1500⟩ ∧
    fine337 true (.inaccurate true true false) = noFine := by decide +kernel

private def atGuide : TravelGoods := ⟨800,400,200,1000,10000,20000,90000,60000,110000⟩

theorem guideLimits :
    personal413 atGuide true true false false (some true) (some true) = .value .acquisitionState ∧
    personal413 {atGuide with cigarettes := 801} true true false false none none =
      .value .commercialRomania ∧
    within413 {atGuide with beerMl := 110001} = false ∧
    personal413 atGuide true true false false none (some true) = .blocked (.disputed 41301) := by
  decide +kernel

theorem movementEvidence :
    suspended412 jan 1 (.missing (some (ymd 2026 5 1,.completion))) false none = .value none ∧
    suspended412 jan 1 (.missing (some (ymd 2026 5 2,.completion))) false none = .value (some 1) ∧
    lossRelief418 true (some true) (.natural 1 1 false) = .value true ∧
    lossRelief418 true (some true) (.natural 1 1 true) = .value false := by decide +kernel

private def consignment : CommercialMovement :=
  ⟨jan,jan.serial,2,some feb.serial,false,true,true,false,true,false,none,none,.none,false,none⟩

theorem movementParties :
    commercial414 consignment = .value (.certifiedConsignee 2 feb.serial) ∧
    commercial414 {consignment with certifiedSender := false, detectedIn := some 3} =
      .value (.guarantorAndParticipantsJointly 3 true) ∧
    commercial414 {consignment with detectedIn := some 3, actualPlace := some (ymd 2029 1 2,4)} =
      .value (.guarantorAndParticipantsJointly 3 false) ∧
    suspended412 jan 1 (.unawareGuarantor end26 (some (ymd 2027 1 31,.completion))) false none =
      .value none := by decide +kernel

theorem permitAndConfiscation :
    fine449 (.inl .j) false false false false =
      some ⟨⟨2000,5000⟩,.none,false,none,false,false,.maySuspend⟩ ∧
    fine449 (.inr .k) false true true false =
      some ⟨⟨20000,100000⟩,.proceeds,true,some ⟨1,3⟩,false,false,.none⟩ := by decide +kernel

theorem localSelection :
    fee486 true true (.divorce (some (1/2))) = .value 750 ∧
    netFee487 100 (.educationOrYouth true) (some 1) = .value 100 ∧
    exemption137 end26.serial (some true) (some false) (some true)
      ⟨some 1,none,none,none⟩ (.home 1) = .value false ∧
    exemption137 (end26.serial+1) (some true) (some false) (some true)
      ⟨some 1,none,none,none⟩ (.attachedLand 1) = .value true ∧
    exemption137 (end26.serial+1) (some true) (some false) (some true)
      ⟨some 1,none,none,none⟩ (.attachedLand 2) = .value false := by decide +kernel

private def row : Comparison := ⟨true,-5000,0,some 20,false,false,false,false,false⟩

theorem vatNoticeAndTitle :
    notice5 dec.serial false dec row = .value (.requiredBy (ymd 2026 1 5)) ∧
    notice5 dec.serial false dec {row with taxDifferenceLei := 4999} = .value .discretionaryRisk ∧
    notice5 dec.serial true dec row = .value .unavailable ∧
    prefill3 true (ymd 2026 10 1) end26 (some 0) =
      .value (some ⟨ymd 2027 1 5,false,true,true⟩) := by decide +kernel

theorem vatRepeals :
    responseLimit5 dec.serial false = .value none ∧
    noticeFine7 dec.serial jan.serial false true false false .large = .value noFine ∧
    noticeRegime jan.serial false = .article7Repealed ∧
    noticeRegime (ymd 2026 3 8) false = .article7Repealed ∧
    notice5 (ymd 2026 3 9) false janEnd row = .value .unavailable ∧
    risk8 (ymd 2026 3 9) false true = .value false := by decide +kernel

theorem paymentCaps :
    dailyCash ⟨jan.serial,.paymentB2B false,[(1,5000),(2,5000)],0,false,false⟩ =
      .value ⟨0,false,.value 0⟩ ∧
    dailyCash ⟨jan.serial,.paymentB2B false,[(1,6000),(2,5000)],0,false,false⟩ =
      .value ⟨1000,false,.value 500⟩ ∧
    dailyCash ⟨jan.serial,.individualTrade false,[(1,13000)],0,false,false⟩ =
      .value ⟨3000,false,.value 750⟩ := by decide +kernel

theorem loanGrouping :
    dailyCash ⟨jan.serial,.individualFinancing,[(1,1)],0,false,false⟩ =
      .value ⟨1,false,.blocked (.unresolvedRef 1203)⟩ ∧
    financingFines (ymd 2026 5 22) [[1200,1200],[100]] false = .value [600,500] := by decide +kernel

theorem workingDayTill :
    till4_2 cal jan.serial false 51000 none =
      .value ⟨50000,1000,some (ymd 2026 1 5),none⟩ ∧
    till4_2 cal jan.serial true 501000 (some (jan.serial,1000)) =
      .value ⟨500000,0,none,some (ymd 2026 1 6)⟩ := by decide +kernel

theorem accountTransition :
    paymentAccount cal dec.serial dec.serial true true none none = .value noFine ∧
    paymentAccount cal dec.serial jan.serial true true none none = .value ⟨3000,10000⟩ ∧
    paymentAccount cal jan.serial (ymd 2026 3 26) true true none none = .value noFine ∧
    paymentAccount cal jan.serial (ymd 2026 3 27) true true none none = .value ⟨3000,10000⟩ := by
  decide +kernel

theorem cardDistinction :
    receipt1 jan.serial true false false .cardOnly .standard false =
      .value ⟨true,false,true,true,false,false,false⟩ ∧
    receipt1 jan.serial true false false .cardOnly .cardOnlyVending false =
      .value ⟨false,false,false,false,false,false,false⟩ := by decide +kernel

theorem narrowSuspension :
    suspendedReceiptFields (ymd 2025 12 7) = false ∧
    suspendedReceiptFields (ymd 2025 12 8) = true ∧
    suspendedReceiptFields (ymd 2027 10 31) = true ∧
    suspendedReceiptFields (ymd 2027 11 1) = false ∧
    connection3_1 jan.serial true (some dec.serial) false = .value ⟨8000,10000⟩ ∧
    registerFine11 jan.serial .noRegister none false false =
      .value ⟨⟨10000,20000⟩,.unjustified,true,false⟩ := by decide +kernel

theorem sixBands :
    cashMatrix 300 10000 = .value 2000 ∧ cashMatrix 300 9999 = .value 5000 ∧
    cashMatrix 1000 40000 = .value 6000 ∧ cashMatrix 1000 20000 = .value 12000 ∧
    cashMatrix 1001 40000 = .value 15000 ∧ cashMatrix 1001 20000 = .value 30000 := by decide +kernel

theorem twoConsecutiveYears :
    annualSize microLimit = .micro ∧ annualSize smallLimit = .small ∧
    accountingStatus microLimit smallLimit .micro false false = .value ⟨.micro,false,false⟩ ∧
    accountingStatus smallLimit smallLimit .micro false false = .value ⟨.small,true,true⟩ ∧
    accountingStatus auditLimit auditLimit .small true false = .value ⟨.small,false,false⟩ := by
  decide +kernel

theorem annualDates :
    filing36 cal dec (.annual true false) = .value (ymd 2026 6 2) ∧
    filing36 cal dec (.annual false false) = .value (ymd 2026 4 30) ∧
    rawFiling36 janEnd (.annual true true) = .value (janEnd.serial+150) ∧
    rawFiling36 janEnd (.annual false true) = .value (janEnd.serial+120) ∧
    late42 false 15 = ⟨300,1000⟩ ∧ late42 false 16 = ⟨1000,3000⟩ ∧
    late42 false 31 = ⟨1500,4500⟩ := by decide +kernel

private def employer : Employer := ⟨50,0,0,false,false,4000⟩

theorem jobQuota :
    quota78 jan {employer with total := 49} .fullBudget =
      .value ⟨false,0,0,0,0,false,none,false⟩ ∧
    quota78 jan employer .fullBudget =
      .value ⟨true,2,2,8000,0,true,some (ymd 2027 1 31),false⟩ ∧
    quota78 jan employer (.mixed 4000 4000 (some (.ownWork true true true))) =
      .value ⟨true,2,2,4000,4000,true,some (ymd 2027 1 31),false⟩ ∧
    quota78 jan employer (.mixed 3999 4001 (some (.ownWork true true true))) =
      .blocked (.conflict 78 78) := by decide +kernel

theorem independentBars :
    impositionLimit13 (.single janEnd) none none = .value (some (ymd 2026 7 31)) ∧
    impositionLimit13 (.single janEnd) (some ⟨feb.serial,end26.serial,janEnd⟩) none =
      .value (some (ymd 2027 1 31)) ∧
    execution14 janEnd (.delivered (ymd 2026 3 31)) end26.serial =
      .value (.served (ymd 2026 3 31)) ∧
    execution14 janEnd (.delivered (ymd 2026 4 1)) end26.serial = .value .barred := by decide +kernel

theorem sanctionBasis :
    bounds8 end26.serial .localOrSector = .value ⟨25,5000⟩ ∧
    reduced28 .general ⟨100,500⟩ 400 end26.serial (end26.serial+15) = .value (some 50) ∧
    reduced28 .urbanism ⟨100,500⟩ 400 end26.serial (end26.serial+15) = .value (some 200) ∧
    reduced28 .general ⟨100,500⟩ 400 end26.serial (end26.serial+16) = .value none ∧
    appeal31 .offender .entireReport 20 35 = true ∧
    appeal31 .offender .entireReport 20 36 = false := by decide +kernel

end Checks

namespace Checks

theorem generalAndSectorRules :
    sectorPayment .otherGeneral ⟨100,500⟩ 400 jan.serial janEnd.serial = .value none ∧
    sectorPayment .cash ⟨3000,10000⟩ 4000 jan.serial jan.serial = .value none ∧
    sectorPayment .cpf ⟨1000,5000⟩ 3000 jan.serial jan.serial = .value none ∧
    sectorImposition .cpf jan = ymd 2031 1 1 ∧
    sectorImposition .fiscalCode jan = ymd 2026 7 1 ∧
    canAssess450 .localPolice (.inr .k) = true ∧
    canAssess450 .localPolice (.inr .n) = false ∧
    amefAppealStaysExecution (.inl .noRegister) = false := by decide +kernel

theorem cpfAggregation :
    aggregate336 [(.tComma 50,250000),(.kk_ll_oo,150000),(.t,5000),(.t,5000),(.t,5000)]
      .large false jan.serial = .value 410000 := by decide +kernel

theorem allPostRepealNotices (d : Day) (cashVat : Bool) (due : Date) (comparison : Comparison)
    (after : d ≥ ymd 2026 3 9) :
    notice5 d cashVat due comparison = .value .unavailable := by
  simp [notice5, noticeRegime, after]
  <;> rfl

theorem accountScope (formed asOf : Day) (active : Bool)
    (account : Option Day) (continuous : Option Bool)
    (order : ¬ (asOf < formed || account.any (fun d => d < formed || d > asOf)) = true) :
    paymentAccount cal formed asOf false active account continuous = .value noFine := by
  simp [paymentAccount, order]
  <;> rfl

theorem creditInstitutionDelay :
    centralCosts cal .principal 10000 jan.serial (.bankFailure jan.serial (ymd 2026 1 7)) false =
      .value ⟨2,1,0⟩ ∧
    centralCosts cal .principal 10000 jan.serial (.compensation (ymd 2026 1 3)) false =
      .value ⟨4,2,0⟩ ∧
    centralCosts cal .principal 10000 jan.serial .insolvency false = .blocked (.unresolvedRef 179) ∧
    centralCosts cal .principal 10000 jan.serial
      (.dissolution (ymd 2026 1 4) none janEnd.serial) false = .value ⟨4,2,0⟩ := by decide +kernel

end Checks

end RoFiscal.L2.ProcSanctions_SpecB_Astra63
