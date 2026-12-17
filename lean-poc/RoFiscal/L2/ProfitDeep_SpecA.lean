-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title II Profit Tax Deep Rules (Arts. 25, 26, 28, 32, 33, 40^1-40^5).
-- ABOUTME: Uses core Lean 4.36.0 with exact Rat arithmetic, Verdict uncertainty handling, HG 1/2016 drift proofs, and kernel-verified SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T02

namespace RoFiscal.L2.ProfitDeep_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Every active Title II statutory node in Lane C (`Arts. 25, 26, 28, 32, 33, 40^1–40^5`: 118 active
paragraphs + 1 unnumbered whole article `Art. 40^1`) plus 8 direct Title II cross-references
(`Art. 17`, `Art. 31(2)`, `Art. 42^5(1)-(2)`, `Art. 45(19), (21^2), (21^3), (23)`) is pinned below
and kernel-verified fresh against `RoFiscal.Generated.CF.T02.tree` (`legislatie.just.ro`, 2026
consolidated text reflecting `OUG 8/2026` effective `2026-02-25`, `Legea 239/2025`, and `OUG 89/2025`).

Explicit corpus facts verified below by kernel theorems:
- `Art. 33^1` (`desig = 3301`) does NOT exist in Legea 227/2015 (`T02.tree.find 3301 = none`).
- `Art. 40^3(8)` (`art = 4003, para = 800`) is repealed (`2021-09-03`).
- `Art. 40^2(4^1)` and `Art. 40^2(11)` do NOT exist in `T02.tree`: the `EUR 500,000` affiliated
  non-asset-financing sub-cap lives directly inside `Art. 40^2(4)`, and fiscal group consolidation
  under `Art. 42^5(1)-(2)` evaluates each member individually before algebraic summation.
- `Art. 27` (`desig = 2700`, referenced in stale HG 1/2016 `pct. 40^1`) is repealed (`2018-01-01`).
-/

/-- Exact active Title II Profit Tax Deep Rules citations (119 Lane C nodes + 8 direct T02 cross-refs = 127). -/
def profitDeep_specA_cites : List Cite := [
  -- Art. 25: Expense deductibility (18 active paragraphs, amended 2026-02-25)
  { art :=  2500, para :=  100, textSha := 0xc278b594c1c9e0116422ab3c88ac2ed71932ed69fe46fb4fbae824f5fe5055ab }, -- Art. 25(1)
  { art :=  2500, para :=  200, textSha := 0xa0635f9dddd29b598992012ed106fd2af838051716639a325adbb11fadc30337 }, -- Art. 25(2)
  { art :=  2500, para :=  201, textSha := 0x0ba666971d918c23030747e97fe218c34955d4e500d30def3de0d483c6bd1e4b }, -- Art. 25(2^1)
  { art :=  2500, para :=  300, textSha := 0x5eb29f3c04598f21f3f5e22e5702f474ead2c5b1cb4c73f5c9b3e882575fb53a }, -- Art. 25(3)
  { art :=  2500, para :=  400, textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead }, -- Art. 25(4)
  { art :=  2500, para :=  401, textSha := 0x27f0356f0f75cabbaec45741f39f4cbfa1cf4c93064eb36cafd6610915fd1a00 }, -- Art. 25(4^1)
  { art :=  2500, para :=  500, textSha := 0x912a3a0f27a400a380207d61d405d453b57fd5b79e9daf2c812766add577b578 }, -- Art. 25(5)
  { art :=  2500, para :=  600, textSha := 0xf0d2deab0181def39c3c48254e1eb2c11357f12a04ecfdf14394cf7b42271fcf }, -- Art. 25(6)
  { art :=  2500, para :=  700, textSha := 0x03ca609a85445b9526b057b5e994ecdea6473e34b5b7f47e52c31efb5e139290 }, -- Art. 25(7)
  { art :=  2500, para :=  800, textSha := 0x4e1986617100f8b6cae0640240f35c1f915f5d644e2057c7fe89b96b38be32bf }, -- Art. 25(8)
  { art :=  2500, para :=  900, textSha := 0xae38738a15aadabcb5a391cde4e761045d720c6f6a2f91776ca925aee1f8bccd }, -- Art. 25(9)
  { art :=  2500, para := 1000, textSha := 0x1552761053f091fca3e934187682273320c2627ba19c0e85dbbc36cfebc79c40 }, -- Art. 25(10)
  { art :=  2500, para := 1100, textSha := 0x58ab0ae0f7a5c390b31253af1fcbabe099cd5b3745525fd801e0fea563c06bd0 }, -- Art. 25(11)
  { art :=  2500, para := 1200, textSha := 0x9c8ac9bb4968890b0098108a3c085cbff3a8a72659b3db90b8e4cf51a7e15db4 }, -- Art. 25(12)
  { art :=  2500, para := 1201, textSha := 0xa0457c7182386559cc102e5db8660e82479dfa0818fae8c61c93ee71bcb91af9 }, -- Art. 25(12^1)
  { art :=  2500, para := 1300, textSha := 0x6d8c8f202efeb7e313270280ccd5e6435be9e7ff3506f6a3bdd1ec95b4fdcd77 }, -- Art. 25(13)
  { art :=  2500, para := 1400, textSha := 0x4ca6ad0c2cf3b07bc7ac6d132cb96afea107a42762f00cc99ee066e7a5c87fa5 }, -- Art. 25(14)
  { art :=  2500, para := 1500, textSha := 0x310d806c706a9e3f63fcd2f8ec483c7d3274b9522442a462508b3314944b5e71 }, -- Art. 25(15)
  -- Art. 26: Reserves & provisions (13 active paragraphs, amended 2026-02-25)
  { art :=  2600, para :=  100, textSha := 0x9464e2597291482116029d1abb277cfc1e9e40ac4bf166c812be31dd94c94cab }, -- Art. 26(1)
  { art :=  2600, para :=  200, textSha := 0x331d001d376ac6d546125085f2a4b6850d943c77c93303a6b473e4fd0288229c }, -- Art. 26(2)
  { art :=  2600, para :=  300, textSha := 0xd43ec54027a9b1a5bc2397acd8083757c407feb7ab5dfe78560ed2310e88ef37 }, -- Art. 26(3)
  { art :=  2600, para :=  400, textSha := 0x037b0d40e61dc922eda632f44be670bf3169f1b1834006b3ac0f438951886a57 }, -- Art. 26(4)
  { art :=  2600, para :=  500, textSha := 0x1cc998a1cdb36f51974a575ca3c47340c94754f2930743ff7b23159e8bc45579 }, -- Art. 26(5)
  { art :=  2600, para :=  600, textSha := 0x6feb93ce5bcf52e8a0a5ed33e53e823b91fe4c0b8937b9747289bd3ec6237570 }, -- Art. 26(6)
  { art :=  2600, para :=  700, textSha := 0x6ef6b98f00bfd12ec0d29d607b12e4d6fe199339a4b3d9ba170f911112a2f1da }, -- Art. 26(7)
  { art :=  2600, para :=  800, textSha := 0xae1362bc41fcf70793d85a8814b5cb7db39d788073d3149f9e72cdb1e1e267a2 }, -- Art. 26(8)
  { art :=  2600, para :=  900, textSha := 0x033f7390e78a4943a1dd54501d42a4a4e430e86453001b868a90fbd903e4d0dc }, -- Art. 26(9)
  { art :=  2600, para :=  901, textSha := 0x3d460b1e9449996e78f619fb9978b58a613c4e8a1c6a8740e93afcbaa2911c92 }, -- Art. 26(9^1)
  { art :=  2600, para := 1000, textSha := 0x7010a44e63129f72862056022e471b707219b8d58d4f9dab080b7ec81c3d0329 }, -- Art. 26(10)
  { art :=  2600, para := 1100, textSha := 0x97f7a4cc691551453827471891b51c63743ee114effc7efd3428c9d1f834ff55 }, -- Art. 26(11)
  { art :=  2600, para := 1200, textSha := 0xc28d7ebacd297175f3c25c77aba3514640e1316a47484c43275f76ff46aed60d }, -- Art. 26(12)
  -- Art. 28: Fiscal depreciation (29 active paragraphs, amended 2026-02-25)
  { art :=  2800, para :=  100, textSha := 0x53be4965750a96122b932ff082c9fb3dd1da0e40cdd085d7c1b7231676874533 }, -- Art. 28(1)
  { art :=  2800, para :=  200, textSha := 0x12d9e164d4745275b8f5b1878c9b636dfa078211f4cbd5862d42c5a093009232 }, -- Art. 28(2)
  { art :=  2800, para :=  300, textSha := 0x7a8e3f3ff34fdc0bed93dc4f7681659c4d101243d8b47dba4863155ac632cc84 }, -- Art. 28(3)
  { art :=  2800, para :=  400, textSha := 0x4a85bd8b618df4402c16f77bc386719ecd9fd23003d9d51bc590d45029b817db }, -- Art. 28(4)
  { art :=  2800, para :=  500, textSha := 0xc140bb537c1bc9d43ce6af7cbc310b3d7c8019aca3997efbcf5d9dbeeef890fc }, -- Art. 28(5)
  { art :=  2800, para :=  600, textSha := 0x2082e5888277bb22b3f8fe5d1dfe619c33cd58f5c8c16a88ee4d9a5148068478 }, -- Art. 28(6)
  { art :=  2800, para :=  700, textSha := 0x8bddcb0ddca83ee204365935f2cf0ce223e64f8fd8ee0087d9f9cb2c6b367aef }, -- Art. 28(7)
  { art :=  2800, para :=  800, textSha := 0xa6ca7a93bc4d2cca97ba1be7e6b08314a8fa5c3a424ba11e4759f8a6007e6e6a }, -- Art. 28(8)
  { art :=  2800, para :=  801, textSha := 0x3895ef731cff6cc33695d08ea5769c28d017668bcba3f2394589f057611a703c }, -- Art. 28(8^1)
  { art :=  2800, para :=  802, textSha := 0x8de316c19917be88e27c85adb7c99eacd5c10d286bfe3d6f3d6885b2511725cd }, -- Art. 28(8^2)
  { art :=  2800, para :=  803, textSha := 0xe13cfde8762ebbb4d2f42937ff07af2bbe4f908a0f9770ee4d58ce0c2937cf8e }, -- Art. 28(8^3)
  { art :=  2800, para :=  900, textSha := 0x489eb8a76678451393035dbf6959aeb7db00eb4a00aa3127c84f64d0ae8c22bc }, -- Art. 28(9)
  { art :=  2800, para := 1000, textSha := 0x41d17da9218dd19d3739f87afe398fbbdf14e05014ce4e1de6da58a33b205c75 }, -- Art. 28(10)
  { art :=  2800, para := 1100, textSha := 0xa8bf16fc14b0a440e0a11483793c3e75e58a7cdc895450ac267dcec5d0bf92cd }, -- Art. 28(11)
  { art :=  2800, para := 1200, textSha := 0x419092efdb428277b24b5d9a0c942e2f9e55b070ec0ac490af2684ef922780ed }, -- Art. 28(12)
  { art :=  2800, para := 1300, textSha := 0xa7865c8bc6fda6e1b4678162018bbcc5df9a10a9477bf501832f7c16db403db4 }, -- Art. 28(13)
  { art :=  2800, para := 1400, textSha := 0xbaa80cec540e63e1be622570318230fc66e62ee05dd1228d9fd3005c3320107b }, -- Art. 28(14)
  { art :=  2800, para := 1500, textSha := 0xae930dfecceed8e173054c37dda5538f9f68b61505464626ac7b77483a7bba2a }, -- Art. 28(15)
  { art :=  2800, para := 1600, textSha := 0x33e6d97315462886766353e2205d8a7073e368b464eb257bb9cd25ef84e6d27c }, -- Art. 28(16)
  { art :=  2800, para := 1700, textSha := 0x0f89722441e1027265a3abf636a794cedf2f03ddbc3e126192bb055ac794e04d }, -- Art. 28(17)
  { art :=  2800, para := 1800, textSha := 0xeae2aaf99756cfa11bc39b9b641bb5a7dac4414283d259c1b2091a1965a9d595 }, -- Art. 28(18)
  { art :=  2800, para := 1900, textSha := 0x170e3768ec7e22e5bfb13fe26b22fccdc4c649d60f181a5423eca76500ea188f }, -- Art. 28(19)
  { art :=  2800, para := 2000, textSha := 0x46a246eda860db6ad1842efed7188e419ac24e4f96aacbd8b2cb2d87c9014e6a }, -- Art. 28(20)
  { art :=  2800, para := 2100, textSha := 0xeb17cecd03468545af2f9938b0ab9afb9603bcaaebc646ab3f93ff9a84e37ef5 }, -- Art. 28(21)
  { art :=  2800, para := 2200, textSha := 0x58459df425e0931d4e9ebd935ea0916b057e285fd1f165474e60e7a19b211319 }, -- Art. 28(22)
  { art :=  2800, para := 2300, textSha := 0x63391f94ecd525f0c0618c0da6bcb3dd9a1516dab7a788062ddd57963da0d317 }, -- Art. 28(23)
  { art :=  2800, para := 2400, textSha := 0x9216c56de5ec6e4a91079752be45d684e29eb8f1bdfb1252dd0ca366d530c439 }, -- Art. 28(24)
  { art :=  2800, para := 2500, textSha := 0x4d1834ebb69e9deb5c2742a1dc85b564949ed0ff0b18b066d6524494cf1cef5f }, -- Art. 28(25)
  { art :=  2800, para := 2600, textSha := 0x0732eb9fc7d4cd32af78144b607eee472a020e52c47a318fe46b5369425fd7e1 }, -- Art. 28(26)
  -- Art. 32: Domestic reorganizations (7 active paragraphs)
  { art :=  3200, para :=  100, textSha := 0x2ff4ee4e8aba3f3ff0567195c229b49668c70b5069b58b14c3f5740dfec34786 }, -- Art. 32(1)
  { art :=  3200, para :=  200, textSha := 0xf669d96cb9a2c20a38b2672c7b2e63e4bc1f248fe5ee4bd291005072aa39ce76 }, -- Art. 32(2)
  { art :=  3200, para :=  300, textSha := 0x733bc66d3527e06faadab246746d1153ef15546d8c65373fadde34d1070649fc }, -- Art. 32(3)
  { art :=  3200, para :=  400, textSha := 0xd8ccc8aae36c7f84d8fa389352e6ccc783e02bb652c11348f1d5b51f1e7620ac }, -- Art. 32(4)
  { art :=  3200, para :=  500, textSha := 0xb9e98d62e0093cc6dc80ee6604e5ac94f51d20e327f91ae1b946052cb1bf5e9a }, -- Art. 32(5)
  { art :=  3200, para :=  600, textSha := 0x0b3440f78fdccb2622520d9d0a54b58a65eaf758affb945d5bb4e41275966cfc }, -- Art. 32(6)
  { art :=  3200, para :=  700, textSha := 0x1fb100b370e900f1dfafc514228519b767dfd3e607498f7f3d8c839278030649 }, -- Art. 32(7)
  -- Art. 33: Cross-border EU reorganizations (13 active paragraphs; Art. 33^1 does NOT exist)
  { art :=  3300, para :=  100, textSha := 0xf86b59c66e2a60743e087facc2779f9bda0b3de21c23c624125101054227859a }, -- Art. 33(1)
  { art :=  3300, para :=  200, textSha := 0x7e4d34089535bf691627eff96c7fc984d296f6f47793fe92358683ab023fc72f }, -- Art. 33(2)
  { art :=  3300, para :=  300, textSha := 0xd5de465645cdd9c36e7ee3bbd896450c33a78c8139028997492ea21a3ad1cb8a }, -- Art. 33(3)
  { art :=  3300, para :=  400, textSha := 0xca6d41da5dd9fc0ae18ae504b1c5cf9d1afd4f10a16d87cebb65753b16bd7378 }, -- Art. 33(4)
  { art :=  3300, para :=  500, textSha := 0xc16cac6968bbcf0538cf1c6851e4c531930eb268b814bf51da9ac7987f1512f9 }, -- Art. 33(5)
  { art :=  3300, para :=  600, textSha := 0x7ac24e34a399bce58a4746c7409f55efff6934af268f5d218d80a84ff4647b84 }, -- Art. 33(6)
  { art :=  3300, para :=  700, textSha := 0x80a635e31e8fca6c9632e83e1bfe6adce321450e63f3205d06b2d5ec3569e963 }, -- Art. 33(7)
  { art :=  3300, para :=  800, textSha := 0x005a976668354121ed0f47374570be3bc73131cbba504c584833caf6817f3e4a }, -- Art. 33(8)
  { art :=  3300, para :=  900, textSha := 0x91a870d58b562f77e21a17f361e16902720d3c64b2238caf03d0c6959a942e05 }, -- Art. 33(9)
  { art :=  3300, para := 1000, textSha := 0x92d767a5ba9af083b03fff0e6605e0eceec7c5dc691b4a4a17e702363f716a21 }, -- Art. 33(10)
  { art :=  3300, para := 1100, textSha := 0x393af9f8d384b65760076aebefec7b234897f3355a42bb05426cefeffc815dd1 }, -- Art. 33(11)
  { art :=  3300, para := 1200, textSha := 0x98330559f65da310e4cf32d93a6a072d5e3032a09be7d27afd7c491dfe5298e0 }, -- Art. 33(12)
  { art :=  3300, para := 1300, textSha := 0x196293abbd6211d76672002ddd9700fb9bde5782a7a545efd0b9c1ab3e5bae01 }, -- Art. 33(13)
  -- Art. 40^1: ATAD specific definitions (unnumbered whole article)
  { art :=  4001, para :=    0, textSha := 0x57970b985da8e99748ad9b13d02679c9b63cf2abec841dad947190aa0f638d28 }, -- Art. 40^1
  -- Art. 40^2: ATAD borrowing cost limitation (10 active paragraphs, amended 2024-12-05)
  { art :=  4002, para :=  100, textSha := 0x9223c540064ef6dd1e6dcd9f2bccb1416b0f88d54889d9f5e6e0c563fc1887be }, -- Art. 40^2(1)
  { art :=  4002, para :=  200, textSha := 0xa21efb09f7ec6ce78a3b367d305bd004f4277a13af140fa3336e2f894bfec06b }, -- Art. 40^2(2)
  { art :=  4002, para :=  300, textSha := 0x3a06fb82b024b3a98d3bc2bb18cb30ca7d24612d839bbb3a4eed7e7524382bff }, -- Art. 40^2(3)
  { art :=  4002, para :=  400, textSha := 0xa2be2fcdd942dffe355dc7b1d8a9b6bd10760ea8e89e43eafb69066d4c55567c }, -- Art. 40^2(4)
  { art :=  4002, para :=  500, textSha := 0xb433be6e8a3882f6ea987b73fad3e01fd007d49fb387a1fc7d6a400fccb3f7e5 }, -- Art. 40^2(5)
  { art :=  4002, para :=  600, textSha := 0x6e47dfe1af52997a25949258bc70e7bae8edc562f761a67d2581b9105f17bf35 }, -- Art. 40^2(6)
  { art :=  4002, para :=  700, textSha := 0x395ca188b141b193cb48b2e28abe82b0fec9df482bc7463880fc0c067561618f }, -- Art. 40^2(7)
  { art :=  4002, para :=  701, textSha := 0xc176fbeff1ea7034c98b90927de5d59770f406c85ac6e98c0d123f6ceaf65747 }, -- Art. 40^2(7^1)
  { art :=  4002, para :=  800, textSha := 0x5ba6a3ed56e8acf03af429803c25d305866cf5b3f1f5ebb2a616e07f286b8092 }, -- Art. 40^2(8)
  { art :=  4002, para :=  900, textSha := 0x2a559e97b6632f143f98f3ecc57f700a3f7859878dc1e11a2f3e7b2ed4aaf9f8 }, -- Art. 40^2(9)
  -- Art. 40^3: ATAD exit taxation (14 active paragraphs; para (8) repealed 2021-09-03)
  { art :=  4003, para :=  100, textSha := 0xfc866c5cf0c61df6b707dd8efecd7c31f986189c04189cac7faa2d5ff2564b53 }, -- Art. 40^3(1)
  { art :=  4003, para :=  200, textSha := 0xe821b152b012790f4d9410bf86eb094058bbff86cf1159b6fd9fa136b3014740 }, -- Art. 40^3(2)
  { art :=  4003, para :=  300, textSha := 0x75cb71c3db5f301ea4b12a979a1c4c31a77574313d4f7a3bed0d268fed91c7a7 }, -- Art. 40^3(3)
  { art :=  4003, para :=  400, textSha := 0x9083c9e70f0c556926347e83ac9986e20c431cc7fe0b3a44ca0ceb5764624ac3 }, -- Art. 40^3(4)
  { art :=  4003, para :=  401, textSha := 0x058f8c3b9cecba68260e574b0789c3249de8f9985655f6bf9a513c6f5aa335b3 }, -- Art. 40^3(4^1)
  { art :=  4003, para :=  402, textSha := 0xc227d2157e206a9635ab4ab771ff9a08e2c02c16140ced31192e3576ded34fa2 }, -- Art. 40^3(4^2)
  { art :=  4003, para :=  403, textSha := 0x9bedab326d63068dbe9b06fbcd9240dd92379acad12cd5ebcabe5c79344befe4 }, -- Art. 40^3(4^3)
  { art :=  4003, para :=  404, textSha := 0xf88bdf8814749de519e3a0272a90e46328a5840a68a72b749e247ba9e767b610 }, -- Art. 40^3(4^4)
  { art :=  4003, para :=  500, textSha := 0x77fe5048b2c4bdcface11f12b4473de685191830964bbb51580a4e7d42c03571 }, -- Art. 40^3(5)
  { art :=  4003, para :=  600, textSha := 0x9d9de70de39cbbecf443a78b3c97be4fbddf9af86ef2be3b13a2866b079d9a9f }, -- Art. 40^3(6)
  { art :=  4003, para :=  700, textSha := 0x4f1a21beaaa340e8015c1753d5dfae8d66b33f5bcd15342c7276f7dd48edbeb9 }, -- Art. 40^3(7)
  { art :=  4003, para :=  900, textSha := 0xe7bac10b76d838c5bd7280fc912ff63c1ecb29e6127dd8f5a3f8dc2a460736d4 }, -- Art. 40^3(9)
  { art :=  4003, para := 1000, textSha := 0x4315424a237241718be149c2e950b7f3ce2e010873eb3ba1a9c5279b5fd2ed02 }, -- Art. 40^3(10)
  { art :=  4003, para := 1100, textSha := 0x5816d15863a0ccc8ad14c66085ce671b797304438742a7d0371f56dc9c988e5f }, -- Art. 40^3(11)
  -- Art. 40^4: ATAD General Anti-Abuse Rule (3 active paragraphs)
  { art :=  4004, para :=  100, textSha := 0xeec107b87d1b0748be387081716c61029dcfc1d447e27efc40b678d4c8d5031b }, -- Art. 40^4(1)
  { art :=  4004, para :=  200, textSha := 0x8039096a50d73b49e6a516daa194de4c5409fb65d71291daf3a42c937c3bebca }, -- Art. 40^4(2)
  { art :=  4004, para :=  300, textSha := 0x3e783d391e04595f4f7db30db5a5d993f1cb67f8bd923503972a616d34b65c81 }, -- Art. 40^4(3)
  -- Art. 40^5: ATAD Controlled Foreign Companies (11 active paragraphs)
  { art :=  4005, para :=  100, textSha := 0x0dd44c8592bb837620e3d14f26b97d7fbf58bc0daa7988ca349fdcb9de4b1f58 }, -- Art. 40^5(1)
  { art :=  4005, para :=  200, textSha := 0x143d8d05848505e4f79c9ab1d20056ca82629302007ca66ebaf270f49627cd5f }, -- Art. 40^5(2)
  { art :=  4005, para :=  300, textSha := 0x49fe43bd8dd13ab686adc6462366bcf022bce1d702b23027daa24f9bc367b493 }, -- Art. 40^5(3)
  { art :=  4005, para :=  400, textSha := 0xe35777c1ca6a46f2c3f977ba060bca1360fd1322a6b6749bcef177eaf59b9fcd }, -- Art. 40^5(4)
  { art :=  4005, para :=  500, textSha := 0x0d99413348243fd05eae2d9c0551000c301c40805f1840d9a35e78c9a900b4f8 }, -- Art. 40^5(5)
  { art :=  4005, para :=  600, textSha := 0xcf95771d2be25d20dcc0dfc5739c5552bea8e8f85fb4ee9e6e8b9c64c5ac7a62 }, -- Art. 40^5(6)
  { art :=  4005, para :=  700, textSha := 0x47b2057f81a1ae9e45a213a22a2a8253e3b94bfc8a42353fee437b52ee78ae66 }, -- Art. 40^5(7)
  { art :=  4005, para :=  800, textSha := 0x29fa27c1de4234d5d04b265c95704ca9f60819a3d5c35b72f5339262b50a15f5 }, -- Art. 40^5(8)
  { art :=  4005, para :=  900, textSha := 0x556853ef21a7796daed77c9a9561b8d22de54f95b9417324031930f123883224 }, -- Art. 40^5(9)
  { art :=  4005, para := 1000, textSha := 0xd2403e9111bf16d4cfb7deb59ae4f5c58e09685ef76a3e62113fec0947fe5a51 }, -- Art. 40^5(10)
  { art :=  4005, para := 1100, textSha := 0x32bd91e237a93d373b765cd3c5a3bc3e02385b06f3aa188413c4dd2cb2101950 }, -- Art. 40^5(11)
  -- Direct Title II cross-references (rate, reorg loss transfer, fiscal group, transitional rules)
  { art :=  1700, para :=    0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17
  { art :=  3100, para :=  200, textSha := 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea }, -- Art. 31(2)
  { art :=  4205, para :=  100, textSha := 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321 }, -- Art. 42^5(1)
  { art :=  4205, para :=  200, textSha := 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46 }, -- Art. 42^5(2)
  { art :=  4500, para := 1900, textSha := 0xd4210b353cf7dac047127116e954c17a1b930d7e9a560a4be343521994571794 }, -- Art. 45(19)
  { art :=  4500, para := 2102, textSha := 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9 }, -- Art. 45(21^2)
  { art :=  4500, para := 2103, textSha := 0x5f4b4f196d3e3a56d7c500700ecde5e29f121d7650178b2f57ebb63b98708a81 }, -- Art. 45(21^3)
  { art :=  4500, para := 2300, textSha := 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590 }  -- Art. 45(23)
]

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches `T02.tree`. -/
def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem profitDeep_specA_cites_count : profitDeep_specA_cites.length = 127 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 127 Title II statutory nodes is active and
    byte-identical (after `normalize_v1`) to `T02.tree` from `legislatie.just.ro`. -/
theorem profitDeep_specA_cites_fresh :
    profitDeep_specA_cites.all citeMatchesT02 = true := by
  decide +kernel

/-- Negative control: mutating a cited SHA-256 digest immediately fails `citeMatchesT02`. -/
theorem profitDeep_specA_cites_catches_mutation :
    citeMatchesT02 { art := 2500, para := 300, textSha := 12345 } = false ∧
    citeMatchesT02 { art := 4002, para := 400, textSha := 99999 } = false := by
  decide +kernel

/-- Corpus sentinels verified in the kernel against `T02.tree`:
    1. `Art. 33^1` (`desig = 3301`) does NOT exist in Legea 227/2015.
    2. `Art. 40^3(8)` is repealed (`2021-09-03`).
    3. `Art. 40^2(4^1)` (`para = 401`) and `Art. 40^2(11)` (`para = 1100`) do NOT exist
       (the `EUR 500,000` affiliated sub-cap is inside `Art. 40^2(4)` and fiscal group members
       apply `Art. 40^2` individually under `Art. 42^5(1)-(2)`).
    4. `Art. 27` (`desig = 2700`, cited by stale HG 1/2016 `pct. 40^1`) is repealed. -/
theorem profitDeep_corpus_sentinels :
    RoFiscal.Generated.CF.T02.tree.find 3301 = none ∧
    (match RoFiscal.Generated.CF.T02.tree.find 4003 with
     | some a => match a.paras.find 800 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T02.tree.find 4002 with
     | some a => a.paras.find 401 == none && a.paras.find 1100 == none
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T02.tree.find 2700 with
     | some a => a.repealed
     | none => false) = true := by
  decide +kernel

/-! ## 2. Exact `Rat` Arithmetic Helpers (Core Lean 4.36.0, zero Mathlib) -/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Non-negative clamp `max(0, a)`. -/
def ratNonNeg (a : Rat) : Rat :=
  ratMax 0 a

/-- Convert a EUR amount into exact RON (lei) using an official 4-decimal `BnrRate`. -/
def eurToLei (eurAmount : Rat) (rate : BnrRate) : Rat :=
  eurAmount * ((rate.ron4 : Rat) / 10000)

/-- Sum of a list of `Rat` values. -/
def ratSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + ratSum xs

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

theorem ratNonNeg_of_nonneg (a : Rat) (ha : 0 ≤ a) : ratNonNeg a = a := by
  unfold ratNonNeg ratMax
  simp [ha]

theorem ratNonNeg_of_nonpos (a : Rat) (ha : a ≤ 0) : ratNonNeg a = 0 := by
  unfold ratNonNeg ratMax
  split
  · next h0 => exact Rat.le_antisymm ha h0
  · rfl

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := Rat.add_le_add_right.mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  exact h1

private theorem rat_add_sub_cancel_left (a b : Rat) : a + (b - a) = b := by
  rw [Rat.sub_eq_add_neg, Rat.add_comm b (-a), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 : 0 + a ≤ (b - a) + a := Rat.add_le_add_right.mpr h
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

private theorem rat_add_le_of_le_sub {a b c : Rat} (h : a ≤ c - b) : b + a ≤ c := by
  have h1 : b + a ≤ b + (c - b) := Rat.add_le_add_left.mpr h
  rw [rat_add_sub_cancel_left] at h1
  exact h1

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr h

private theorem rat_mul_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Rat.mul_pos ha hb

private theorem rat_bnr_pos (rate : BnrRate) : (0 : Rat) < (rate.ron4 : Rat) / 10000 := by
  have hnum : (0 : Rat) < (rate.ron4 : Rat) := Rat.natCast_lt_natCast.mpr rate.pos
  have hden : (0 : Rat) < (10000 : Rat) := by decide +kernel
  have hinv : (0 : Rat) < (10000 : Rat)⁻¹ := by
    have hne : (10000 : Rat) ≠ 0 := by decide +kernel
    have h1 : (0 : Rat) * 10000 < (10000 : Rat)⁻¹ * 10000 := by
      rw [Rat.zero_mul, Rat.mul_comm, Rat.mul_inv_cancel _ hne]
      decide +kernel
    exact Rat.lt_of_mul_lt_mul_right h1 (Rat.le_of_lt hden)
  rw [Rat.div_def]
  exact rat_mul_pos_of_pos hnum hinv

/-! ## 3. Expense Deductibility (`Art. 25`) -/

/-- Standard Romanian corporate income tax rate (`Art. 17`). -/
def citRate : Rat := 16 / 100

/-! ### 3.1 Protocol Expenses (`Art. 25(3) lit. a)`) -/

/-- Statutory protocol deductibility base (`Art. 25(3) lit. a)`):
    `max(0, accountingProfit + citExpense + protocolExpense)`.
    `protocolExpense` includes collected VAT on gifts exceeding 100 lei. -/
def protocolBase (accountingProfit citExpense protocolExpense : Rat) : Rat :=
  ratNonNeg (accountingProfit + citExpense + protocolExpense)

/-- Maximum deductible protocol expense: `2% * protocolBase` (`Art. 25(3) lit. a)`). -/
def protocolCap (accountingProfit citExpense protocolExpense : Rat) : Rat :=
  (2 / 100 : Rat) * protocolBase accountingProfit citExpense protocolExpense

/-- Deductible protocol expense (`Art. 25(3) lit. a)`). -/
def protocolDeductible (accountingProfit citExpense protocolExpense : Rat) : Rat :=
  ratMin (ratNonNeg protocolExpense) (protocolCap accountingProfit citExpense protocolExpense)

/-- Non-deductible protocol excess (`Art. 25(3) lit. a)`). -/
def protocolNonDeductible (accountingProfit citExpense protocolExpense : Rat) : Rat :=
  ratNonNeg protocolExpense - protocolDeductible accountingProfit citExpense protocolExpense

theorem protocol_conservation (accountingProfit citExpense protocolExpense : Rat) :
    protocolDeductible accountingProfit citExpense protocolExpense +
    protocolNonDeductible accountingProfit citExpense protocolExpense =
    ratNonNeg protocolExpense := by
  unfold protocolNonDeductible
  exact rat_add_sub_cancel_left _ _

theorem protocol_bounded_by_cap (accountingProfit citExpense protocolExpense : Rat) :
    protocolDeductible accountingProfit citExpense protocolExpense ≤
    protocolCap accountingProfit citExpense protocolExpense :=
  ratMin_le_right _ _

theorem protocol_nonneg (accountingProfit citExpense protocolExpense : Rat) :
    0 ≤ protocolDeductible accountingProfit citExpense protocolExpense ∧
    0 ≤ protocolNonDeductible accountingProfit citExpense protocolExpense := by
  constructor
  · apply ratMin_nonneg
    · exact ratNonNeg_nonneg _
    · unfold protocolCap
      exact Rat.mul_nonneg (by decide +kernel) (ratNonNeg_nonneg _)
  · unfold protocolNonDeductible
    exact rat_sub_nonneg_of_le (ratMin_le_left _ _)

theorem protocol_zero_when_nonpositive_base (accountingProfit citExpense protocolExpense : Rat)
    (h : accountingProfit + citExpense + protocolExpense ≤ 0) :
    protocolCap accountingProfit citExpense protocolExpense = 0 ∧
    protocolDeductible accountingProfit citExpense protocolExpense = 0 := by
  have hbase : protocolBase accountingProfit citExpense protocolExpense = 0 :=
    ratNonNeg_of_nonpos _ h
  have hcap : protocolCap accountingProfit citExpense protocolExpense = 0 := by
    unfold protocolCap
    rw [hbase, Rat.mul_zero]
  refine ⟨hcap, ?_⟩
  unfold protocolDeductible
  rw [hcap]
  exact Rat.le_antisymm (ratMin_le_right _ _)
    (ratMin_nonneg _ _ (ratNonNeg_nonneg _) Rat.le_refl)

/-! ### 3.2 Social Expenses (`Art. 25(3) lit. b)`), Nursery/Kindergarten (`pct. 3^1`), and Private Scholarships (`Art. 25(13)`) -/

/-- `Art. 25(3) lit. b) pct. 3^1`: max `1,500 lei/month` per child for early childhood education. -/
def earlyEducationChildMonthCapLei : Rat := 1500

/-- `Art. 25(13)`: max `1,500 lei/scholarship` for private scholarships (Legea 376/2004),
    counted inside the 5% social expense ceiling. -/
def privateScholarshipCapLei : Rat := 1500

/-- Eligible portion of a list of per-unit payments subject to an individual statutory cap. -/
def cappedItemsSum (cap : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => ratMin (ratNonNeg x) cap + cappedItemsSum cap xs

/-- Total raw non-negative outlay of a list of per-unit payments. -/
def rawItemsSum : List Rat → Rat
  | [] => 0
  | x :: xs => ratNonNeg x + rawItemsSum xs

structure SocialExpenseInput where
  salaryExpenseFund : Rat                -- Cheltuieli cu salariile personalului (Codul muncii)
  otherSocialExpenses : Rat              -- Art. 25(3) lit. b) pct. 1, 2, 3, 4
  earlyEducationPerChildMonths : List Rat -- Art. 25(3) lit. b) pct. 3^1 (each entry = 1 child-month)
  privateScholarships : List Rat         -- Art. 25(13) (each entry = 1 scholarship)
deriving DecidableEq, Repr

structure SocialExpenseResult where
  socialCap : Rat
  eligibleBefore5PctCap : Rat
  totalOutlay : Rat
  deductible : Rat
  nonDeductible : Rat
deriving DecidableEq, Repr

/-- Exact 5% social expense cap (`Art. 25(3) lit. b)`). -/
def socialExpenseCap (salaryExpenseFund : Rat) : Rat :=
  (5 / 100 : Rat) * ratNonNeg salaryExpenseFund

/-- Evaluate combined social expenses + early-education fees (`<= 1,500 lei/mo/child`) +
    private scholarships (`<= 1,500 lei/scholarship`) under `Art. 25(3) lit. b)` & `Art. 25(13)`. -/
def evalSocialExpenses (inp : SocialExpenseInput) : SocialExpenseResult :=
  let cap := socialExpenseCap inp.salaryExpenseFund
  let eligEdu := cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths
  let eligSch := cappedItemsSum privateScholarshipCapLei inp.privateScholarships
  let eligTotal := ratNonNeg inp.otherSocialExpenses + eligEdu + eligSch
  let rawTotal := ratNonNeg inp.otherSocialExpenses +
                  rawItemsSum inp.earlyEducationPerChildMonths +
                  rawItemsSum inp.privateScholarships
  let ded := ratMin eligTotal cap
  { socialCap := cap
    eligibleBefore5PctCap := eligTotal
    totalOutlay := rawTotal
    deductible := ded
    nonDeductible := rawTotal - ded }

private theorem cappedItemsSum_le_raw (cap : Rat) (xs : List Rat) :
    cappedItemsSum cap xs ≤ rawItemsSum xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x rest ih =>
      unfold cappedItemsSum rawItemsSum
      have h1 : ratMin (ratNonNeg x) cap ≤ ratNonNeg x := ratMin_le_left _ _
      exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr ih)

theorem social_conservation (inp : SocialExpenseInput) :
    (evalSocialExpenses inp).deductible + (evalSocialExpenses inp).nonDeductible =
    (evalSocialExpenses inp).totalOutlay := by
  unfold evalSocialExpenses
  exact rat_add_sub_cancel_left _ _

theorem social_bounded_by_5pct_cap (inp : SocialExpenseInput) :
    (evalSocialExpenses inp).deductible ≤ socialExpenseCap inp.salaryExpenseFund := by
  unfold evalSocialExpenses
  exact ratMin_le_right _ _

theorem social_nonDeductible_nonneg (inp : SocialExpenseInput) :
    0 ≤ (evalSocialExpenses inp).nonDeductible := by
  unfold evalSocialExpenses
  dsimp only
  apply rat_sub_nonneg_of_le
  have h1 : ratMin (ratNonNeg inp.otherSocialExpenses +
              cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths +
              cappedItemsSum privateScholarshipCapLei inp.privateScholarships)
              (socialExpenseCap inp.salaryExpenseFund) ≤
            ratNonNeg inp.otherSocialExpenses +
              cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths +
              cappedItemsSum privateScholarshipCapLei inp.privateScholarships :=
    ratMin_le_left _ _
  have h2 : cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths ≤
            rawItemsSum inp.earlyEducationPerChildMonths :=
    cappedItemsSum_le_raw _ _
  have h3 : cappedItemsSum privateScholarshipCapLei inp.privateScholarships ≤
            rawItemsSum inp.privateScholarships :=
    cappedItemsSum_le_raw _ _
  have h4 : ratNonNeg inp.otherSocialExpenses +
              cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths ≤
            ratNonNeg inp.otherSocialExpenses +
              rawItemsSum inp.earlyEducationPerChildMonths :=
    Rat.add_le_add_left.mpr h2
  have h5 : ratNonNeg inp.otherSocialExpenses +
              cappedItemsSum earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths +
              cappedItemsSum privateScholarshipCapLei inp.privateScholarships ≤
            ratNonNeg inp.otherSocialExpenses +
              rawItemsSum inp.earlyEducationPerChildMonths +
              rawItemsSum inp.privateScholarships :=
    Rat.le_trans (Rat.add_le_add_right.mpr h4) (Rat.add_le_add_left.mpr h3)
  exact Rat.le_trans h1 h5

/-! ### 3.3 Spoilage, Perishables & Technological Losses (`Art. 25(3) lit. d)-e)`) -/

/-- `Art. 25(3) lit. d)`: shrinkage, perishables, handling/storage losses deductible up to statutory limit. -/
def spoilageDeductible (actualLoss statutoryLimit : Rat) : Rat :=
  ratMin (ratNonNeg actualLoss) (ratNonNeg statutoryLimit)

/-- `Art. 25(3) lit. e)`: technological losses deductible within own production/service consumption norm. -/
def techLossDeductible (actualLoss ownNormLimit : Rat) : Rat :=
  ratMin (ratNonNeg actualLoss) (ratNonNeg ownNormLimit)

/-! ### 3.4 Mixed-Use Motor Vehicles `<= 3,500 kg` & `<= 9` Seats (`Art. 25(3) lit. l)-m)`) -/

/-- The 5 statutory 100%-deductible vehicle categories in `Art. 25(3) lit. l) pct. 1–5`. -/
inductive VehicleExemptUse where
  | emergencySecurityCourier          -- pct. 1: urgență, pază și protecție, curierat (exclusiv)
  | salesPurchasingAgents             -- pct. 2: agenți de vânzări și de achiziții
  | paidPassengerOrTaxi               -- pct. 3: transport de persoane cu plată, inclusiv taximetrie
  | paidServicesRentalDrivingSchool   -- pct. 4: prestări servicii cu plată, închiriere, școli de șoferi
  | commercialGoods                   -- pct. 5: vehicule utilizate ca mărfuri în scop comercial
deriving DecidableEq, Repr

structure VehicleExpenseInput where
  vehicleId : Nat
  maxAuthorizedMassKg : Nat           -- Art. 25(3) lit. l): <= 3,500 kg
  passengerSeatsInclDriver : Nat      -- Art. 25(3) lit. l): <= 9 seats incl. driver
  exemptUse : Option VehicleExemptUse -- pct. 1-5 -> 100% deductible regardless of mixed use
  exclusiveBusinessUse : Option Bool  -- supported by foaie de parcurs (HG 1/2016 pct. 16(2))
  isExtraManagementCar : Bool := false -- Art. 25(3) lit. m): >1 car per management/admin person
  baseOperatingExpense : Rat          -- operating, fuel, repairs, insurance, taxes (EXCL. depreciation)
  nonDeductibleVat : Rat              -- VAT denied under Art. 298 (HG 1/2016 pct. 16(3): included in base!)
  leasingFxExpense : Rat := 0         -- Art. 25(3) lit. l) final sentence: leasing FX expense
  leasingFxIncome : Rat := 0          -- Art. 25(3) lit. l) final sentence: leasing FX income
deriving DecidableEq, Repr

structure VehicleExpenseResult where
  applicableBase : Rat
  deductible : Rat
  nonDeductible : Rat
  rateApplied : Rat                   -- 1, 1/2, or 0
deriving DecidableEq, Repr

/-- Whether a vehicle falls within the `Art. 25(3) lit. l)` weight/seating scope (`<= 3,500 kg` and `<= 9` seats). -/
def inVehicle50PctScope (maxMassKg seats : Nat) : Bool :=
  decide (maxMassKg ≤ 3500 ∧ seats ≤ 9)

/-- Total vehicle expense base subject to `Art. 25(3) lit. l)`:
    operating expense + non-deductible VAT (after Art. 298) + net unfavorable leasing FX difference. -/
def vehicleApplicableBase (inp : VehicleExpenseInput) : Rat :=
  ratNonNeg inp.baseOperatingExpense +
  ratNonNeg inp.nonDeductibleVat +
  ratNonNeg (inp.leasingFxExpense - inp.leasingFxIncome)

private def mkVehicleResult (base rate : Rat) : VehicleExpenseResult :=
  let ded := base * rate
  { applicableBase := base
    deductible := ded
    nonDeductible := base - ded
    rateApplied := rate }

/-- Evaluate vehicle operating expense deductibility under `Art. 25(3) lit. l)-m)`.
    Uses `Verdict.ask (.exclusiveBusinessUse vehicleId)` when `exclusiveBusinessUse = none`
    for a non-exempt vehicle inside the `<= 3,500 kg` & `<= 9` seats scope. -/
def evalVehicleExpense (inp : VehicleExpenseInput) : Verdict VehicleExpenseResult :=
  let base := vehicleApplicableBase inp
  if inp.isExtraManagementCar then
    -- Art. 25(3) lit. m): at most one car per management/admin person
    .value (mkVehicleResult base 0)
  else if !inVehicle50PctScope inp.maxAuthorizedMassKg inp.passengerSeatsInclDriver then
    -- Outside <= 3,500 kg / <= 9 seats scope -> 100% deductible
    .value (mkVehicleResult base 1)
  else if inp.exemptUse.isSome then
    -- Statutory exempt category (pct. 1-5) -> 100% deductible
    .value (mkVehicleResult base 1)
  else
    match inp.exclusiveBusinessUse with
    | some true  => .value (mkVehicleResult base 1)
    | some false => .value (mkVehicleResult base (1 / 2))
    | none =>
        (Verdict.ask (.exclusiveBusinessUse inp.vehicleId)
          (.value (mkVehicleResult base 1))
          (.value (mkVehicleResult base (1 / 2)))).collapse

theorem vehicle_mixed_use_50pct_exact (inp : VehicleExpenseInput)
    (hMgmt : inp.isExtraManagementCar = false)
    (hScope : inVehicle50PctScope inp.maxAuthorizedMassKg inp.passengerSeatsInclDriver = true)
    (hNoExempt : inp.exemptUse = none)
    (hMixed : inp.exclusiveBusinessUse = some false) :
    evalVehicleExpense inp = .value (mkVehicleResult (vehicleApplicableBase inp) (1 / 2)) := by
  unfold evalVehicleExpense
  simp [hMgmt, hScope, hNoExempt, hMixed]

theorem vehicle_exempt_use_100pct (inp : VehicleExpenseInput) (u : VehicleExemptUse)
    (hMgmt : inp.isExtraManagementCar = false)
    (hExempt : inp.exemptUse = some u) :
    evalVehicleExpense inp = .value (mkVehicleResult (vehicleApplicableBase inp) 1) := by
  unfold evalVehicleExpense
  by_cases hs : inVehicle50PctScope inp.maxAuthorizedMassKg inp.passengerSeatsInclDriver = true
  · simp [hMgmt, hs, hExempt]
  · simp [hMgmt, hs]

theorem vehicle_heavy_truck_100pct (inp : VehicleExpenseInput)
    (hMgmt : inp.isExtraManagementCar = false)
    (hHeavy : inp.maxAuthorizedMassKg > 3500) :
    evalVehicleExpense inp = .value (mkVehicleResult (vehicleApplicableBase inp) 1) := by
  have hScope : inVehicle50PctScope inp.maxAuthorizedMassKg inp.passengerSeatsInclDriver = false := by
    unfold inVehicle50PctScope
    simp [Nat.not_le.mpr hHeavy]
  unfold evalVehicleExpense
  simp [hMgmt, hScope]

/-- HG 1/2016 `Titlul II pct. 16` worked-example staleness theorem:
    Under historical 20% VAT, a 2,000 lei mixed-use car repair had 200 lei non-deductible VAT
    -> 2,200 base -> 1,100 non-deductible. Under live 2026 21% VAT (`Art. 291(1)`), 50% of 21%
    VAT is 210 lei -> 2,210 base -> 1,105 lei non-deductible (`1,105 ≠ 1,100`)! -/
theorem hg_pct16_vehicle_vat_drift_2026 :
    let repairNet : Rat := 2000
    let staleNonDedVat2016 : Rat := (1 / 2) * ((20 / 100 : Rat) * repairNet)
    let liveNonDedVat2026  : Rat := (1 / 2) * ((21 / 100 : Rat) * repairNet)
    let staleRes := evalVehicleExpense {
      vehicleId := 1, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      exemptUse := none, exclusiveBusinessUse := some false,
      baseOperatingExpense := repairNet, nonDeductibleVat := staleNonDedVat2016 }
    let liveRes := evalVehicleExpense {
      vehicleId := 1, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      exemptUse := none, exclusiveBusinessUse := some false,
      baseOperatingExpense := repairNet, nonDeductibleVat := liveNonDedVat2026 }
    staleRes = .value { applicableBase := 2200, deductible := 1100, nonDeductible := 1100, rateApplied := 1 / 2 } ∧
    liveRes  = .value { applicableBase := 2210, deductible := 1105, nonDeductible := 1105, rateApplied := 1 / 2 } ∧
    staleRes ≠ liveRes := by
  decide +kernel

/-! ### 3.5 Assigned Receivables (`Art. 25(10)-(11)`) & IPO Extra Deduction (`Art. 25(14)`) -/

/-- `Art. 25(10)-(11)`: Net loss on assignment of receivables (`receivableVal - assignmentPrice`)
    is capped at 30% deductibility, except sovereign bonds/debt instruments (100% deductible).
    Note: `Art. 25(3) lit. n)` is `Eliminată`, rendering HG 1/2016 `Titlul II pct. 16^1` stale. -/
def assignedReceivableDeductibleLoss (receivableValue assignmentPrice : Rat)
    (isSovereignOrDebtInstrument : Bool) : Rat :=
  let netLoss := ratNonNeg (receivableValue - assignmentPrice)
  if isSovereignOrDebtInstrument then netLoss else (30 / 100 : Rat) * netLoss

/-- `Art. 25(14)`: `+50%` additional deduction for IPO admission costs and first-year-after-admission
    maintenance costs on a regulated market or MTF in Romania or an exchange-of-information state. -/
def ipoExtraDeduction (eligibleCosts : Rat) (qualifyingMarket : Bool) : Rat :=
  if qualifyingMarket then (50 / 100 : Rat) * ratNonNeg eligibleCosts else 0

/-- Total fiscal deduction for qualifying IPO listing costs: `100% + 50% = 150%` (`Art. 25(14)`). -/
def ipoTotalTaxDeduction (eligibleCosts : Rat) (qualifyingMarket : Bool) : Rat :=
  ratNonNeg eligibleCosts + ipoExtraDeduction eligibleCosts qualifyingMarket

theorem ipo_extra_deduction_is_150pct (c : Rat) (hc : 0 ≤ c) :
    ipoExtraDeduction c true = (1 / 2 : Rat) * c ∧
    ipoTotalTaxDeduction c true = (3 / 2 : Rat) * c := by
  unfold ipoTotalTaxDeduction ipoExtraDeduction
  rw [ratNonNeg_of_nonneg c hc]
  simp only [↓reduceIte]
  have h50 : (50 / 100 : Rat) = (1 / 2 : Rat) := by decide +kernel
  rw [h50]
  constructor
  · rfl
  · have h1 : c + (1 / 2 : Rat) * c = (1 + (1 / 2 : Rat)) * c := by
      rw [Rat.add_mul, Rat.one_mul]
    rw [h1]
    have h32 : (1 + (1 / 2 : Rat)) = (3 / 2 : Rat) := by decide +kernel
    rw [h32]

/-! ### 3.6 Non-Deductible Expenses (`Art. 25(4)`) & Sponsorship Tax Credit (`Art. 25(4) lit. i), lit. ț)`) -/

/-- Structured statutory categories for `Art. 25(4)` non-deductible expenses. -/
inductive Art25_4Category where
  | ownOrForeignCit                                         -- lit. a): own CIT, foreign CIT/income tax, deferred CIT
  | authorityFinesPenalties (isContractual : Bool)          -- lit. b): fines/penalties/late interest (contractual exempt)
  | missingOrDegradedGoods (hasStatutoryException : Bool)   -- lit. c): missing/degraded goods + VAT (7 statutory exceptions)
  | shareholderPersonalBenefit (atMarketPriceForDelivery : Bool) -- lit. d)
  | nonTaxableIncomeDirectExpense                           -- lit. e)
  | badDebtWriteOff (hasStatutoryException : Bool)          -- lit. h): 6 statutory exceptions
  | sponsorshipOrMecenat                                    -- lit. i), ț): always 0% expense deduction!
  | inactiveTaxpayerDoc (isEnforcementOrBankruptcy : Bool)  -- lit. j)
  | imcaOrIcasTax                                           -- lit. u), v): Art. 18^1 IMCA, Arts. 46^1-46^2 ICAS
deriving DecidableEq, Repr

/-- Deductible fraction (`0` or `1`) of an expense under `Art. 25(4)`. -/
def art25_4DeductibleFraction : Art25_4Category → Rat
  | .ownOrForeignCit => 0
  | .authorityFinesPenalties isContractual => if isContractual then 1 else 0
  | .missingOrDegradedGoods hasExc => if hasExc then 1 else 0
  | .shareholderPersonalBenefit atMarket => if atMarket then 1 else 0
  | .nonTaxableIncomeDirectExpense => 0
  | .badDebtWriteOff hasExc => if hasExc then 1 else 0
  | .sponsorshipOrMecenat => 0
  | .inactiveTaxpayerDoc isExc => if isExc then 1 else 0
  | .imcaOrIcasTax => 0

/-- `Art. 25(4) lit. e)`: proportional non-deductible share of common/management expenses when
    accounting cannot directly segregate costs of allocable non-taxable revenues. -/
def nonTaxableProportionalDisallowance (commonExpenses nonTaxableAllocableRev totalRev : Rat) : Rat :=
  if totalRev ≤ 0 then 0
  else ratNonNeg commonExpenses * (ratNonNeg nonTaxableAllocableRev / totalRev)

/-- `Art. 25(4) lit. k)`: NGO / professional association dues deductible up to `EUR 4,000/year`. -/
def ngoDuesDeductible (duesLei : Rat) (bnr : BnrRate) : Rat :=
  ratMin (ratNonNeg duesLei) (eurToLei 4000 bnr)

structure SponsorshipInput where
  sponsorshipAmount : Rat
  turnover : Rat                         -- Cifra de afaceri (Art. 25(4) lit. i) pct. 1)
  citBeforeCredit : Rat                  -- Impozit pe profit datorat înainte de credit (pct. 2)
  beneficiaryInAnafRegister : Bool       -- Art. 25(4) lit. i) & (4^1)
  isUnicefOrSpecialIntlOrg : Bool := false -- Art. 25(4) lit. ț): exempt from ANAF Register
deriving DecidableEq, Repr

structure SponsorshipResult where
  expenseDeductible : Rat                -- Always 0 per Art. 25(4) lit. i)
  turnoverCap : Rat                      -- 0.75% * turnover
  citCap : Rat                           -- 20% * CIT
  statutoryCap : Rat                     -- min(0.75% * turnover, 20% * CIT)
  taxCredit : Rat                        -- actual credit subtracted from CIT
  citAfterCredit : Rat                   -- CIT payable after credit
  carryforward7Yr : Rat                  -- ZERO in 2026! (7-year carryforward abolished)
deriving DecidableEq, Repr

/-- Live 2026 sponsorship / mecenat / UNICEF tax credit under `Art. 25(4) lit. i)` & `lit. ț)`:
    - Expense deduction = `0` (added back to taxable profit).
    - Tax credit = `min(sponsorshipAmount, min(0.75% * turnover, 20% * CIT))` if beneficiary is in
      the ANAF Register (or is UNICEF / special-agreement international org under `lit. ț)`).
    - **Zero 7-year carryforward** (abolished; unused room can only be redirected via D177). -/
def evalSponsorship2026 (inp : SponsorshipInput) : SponsorshipResult :=
  let tCap := (75 / 10000 : Rat) * ratNonNeg inp.turnover
  let cCap := (20 / 100 : Rat) * ratNonNeg inp.citBeforeCredit
  let cap := ratMin tCap cCap
  let eligible := inp.beneficiaryInAnafRegister || inp.isUnicefOrSpecialIntlOrg
  let credit := if eligible then ratMin (ratNonNeg inp.sponsorshipAmount) cap else 0
  { expenseDeductible := 0
    turnoverCap := tCap
    citCap := cCap
    statutoryCap := cap
    taxCredit := credit
    citAfterCredit := ratNonNeg inp.citBeforeCredit - credit
    carryforward7Yr := 0 }

/-- Historical stale HG 1/2016 `Titlul II pct. 18(2)` sponsorship model (0.5% turnover + 7-year carryforward),
    retained solely to formally prove substantive drift against live 2026 `Art. 25(4) lit. i)`. -/
def evalSponsorshipStaleHG2016 (sponsorshipAmount turnover citBeforeCredit : Rat) :
    Rat × Rat × Rat :=
  let cap := ratMin ((5 / 1000 : Rat) * ratNonNeg turnover) ((20 / 100 : Rat) * ratNonNeg citBeforeCredit)
  let credit := ratMin (ratNonNeg sponsorshipAmount) cap
  let citAfter := ratNonNeg citBeforeCredit - credit
  let carryforward7Yr := ratNonNeg sponsorshipAmount - credit
  (credit, citAfter, carryforward7Yr)

theorem sponsorship2026_zero_expense_and_zero_carryforward (inp : SponsorshipInput) :
    (evalSponsorship2026 inp).expenseDeductible = 0 ∧
    (evalSponsorship2026 inp).carryforward7Yr = 0 := by
  unfold evalSponsorship2026
  exact ⟨rfl, rfl⟩

theorem sponsorship2026_credit_bounds (inp : SponsorshipInput) :
    (evalSponsorship2026 inp).taxCredit ≤ (75 / 10000 : Rat) * ratNonNeg inp.turnover ∧
    (evalSponsorship2026 inp).taxCredit ≤ (20 / 100 : Rat) * ratNonNeg inp.citBeforeCredit := by
  unfold evalSponsorship2026
  dsimp only
  split
  · constructor
    · exact Rat.le_trans (ratMin_le_right _ _) (ratMin_le_left _ _)
    · exact Rat.le_trans (ratMin_le_right _ _) (ratMin_le_right _ _)
  · constructor
    · exact Rat.mul_nonneg (by decide +kernel) (ratNonNeg_nonneg _)
    · exact Rat.mul_nonneg (by decide +kernel) (ratNonNeg_nonneg _)

/-- Formal proof that HG 1/2016 `Titlul II pct. 18(2)` is STALE against live 2026 `Art. 25(4) lit. i)`:
    On the exact `pct. 18(2)` worked example (`turnover = 1,002,000`, `taxableProfit = 157,000`,
    `CIT = 25,120`, `sponsorship = 15,000`):
    - Stale HG 1/2016 gave `credit = 5,010`, `CIT due = 20,110`, `7-yr carryforward = 9,990`.
    - Live 2026 statute gives `credit = 5,024` (0.75% turnover = 7,515 > 20% CIT = 5,024),
      `CIT due = 20,096`, and `carryforward = 0`! -/
theorem hg_pct18_sponsorship_stale_proof :
    let stale := evalSponsorshipStaleHG2016 15000 1002000 25120
    let live  := evalSponsorship2026 {
      sponsorshipAmount := 15000, turnover := 1002000, citBeforeCredit := 25120,
      beneficiaryInAnafRegister := true }
    stale = (5010, 20110, 9990) ∧
    live.turnoverCap = 7515 ∧
    live.citCap = 5024 ∧
    live.taxCredit = 5024 ∧
    live.citAfterCredit = 20096 ∧
    live.carryforward7Yr = 0 ∧
    live.taxCredit ≠ stale.1 ∧
    live.carryforward7Yr ≠ stale.2.2 := by
  decide +kernel

/-! ## 4. Reserves & Provisions (`Art. 26`) -/

/-! ### 4.1 Legal Reserve (`Art. 26(1) lit. a)`) -/

/-- Annual 5% legal reserve accrual cap: `5% * max(0, accountingProfit + citExpense)` (`Art. 26(1) lit. a)`). -/
def legalReserveAnnualCap (accountingProfit citExpense : Rat) : Rat :=
  (5 / 100 : Rat) * ratNonNeg (accountingProfit + citExpense)

/-- Statutory cumulative ceiling for legal reserve: `20%` (`1/5`) of subscribed & paid-in capital (`Art. 26(1) lit. a)`). -/
def legalReserveCeiling (subscribedPaidInCapital : Rat) : Rat :=
  (20 / 100 : Rat) * ratNonNeg subscribedPaidInCapital

/-- Remaining room to reach `1/5` of subscribed & paid-in capital. -/
def legalReserveRoom (subscribedPaidInCapital existingReserve : Rat) : Rat :=
  ratNonNeg (legalReserveCeiling subscribedPaidInCapital - ratNonNeg existingReserve)

/-- Deductible legal reserve addition for the fiscal period (`Art. 26(1) lit. a)`). -/
def legalReserveDeductible (accountingProfit citExpense subscribedPaidInCapital existingReserve : Rat) : Rat :=
  ratMin (legalReserveAnnualCap accountingProfit citExpense)
         (legalReserveRoom subscribedPaidInCapital existingReserve)

/-- Updated legal reserve balance after the current period's deductible allocation. -/
def legalReserveNewBalance (accountingProfit citExpense subscribedPaidInCapital existingReserve : Rat) : Rat :=
  ratNonNeg existingReserve +
  legalReserveDeductible accountingProfit citExpense subscribedPaidInCapital existingReserve

/-- Exact conservation & ceiling invariant for `Art. 26(1) lit. a)` legal reserve:
    whenever `existingReserve` is within `[0, 20% * capital]`, adding `legalReserveDeductible`
    never exceeds `20% * capital` and satisfies exact balance conservation. -/
theorem legalReserve_conservation_and_ceiling
    (accountingProfit citExpense subscribedPaidInCapital existingReserve : Rat)
    (hExistNonneg : 0 ≤ existingReserve)
    (hExistLeCeil : existingReserve ≤ legalReserveCeiling subscribedPaidInCapital) :
    legalReserveNewBalance accountingProfit citExpense subscribedPaidInCapital existingReserve ≤
      legalReserveCeiling subscribedPaidInCapital ∧
    legalReserveNewBalance accountingProfit citExpense subscribedPaidInCapital existingReserve -
      existingReserve =
      legalReserveDeductible accountingProfit citExpense subscribedPaidInCapital existingReserve ∧
    legalReserveDeductible accountingProfit citExpense subscribedPaidInCapital existingReserve ≤
      legalReserveAnnualCap accountingProfit citExpense := by
  have hRoomEq : legalReserveRoom subscribedPaidInCapital existingReserve =
      legalReserveCeiling subscribedPaidInCapital - existingReserve := by
    unfold legalReserveRoom
    rw [ratNonNeg_of_nonneg existingReserve hExistNonneg]
    exact ratNonNeg_of_nonneg _ (rat_sub_nonneg_of_le hExistLeCeil)
  refine ⟨?_, ?_, ?_⟩
  · unfold legalReserveNewBalance
    rw [ratNonNeg_of_nonneg existingReserve hExistNonneg]
    have hLeRoom : legalReserveDeductible accountingProfit citExpense subscribedPaidInCapital existingReserve ≤
        legalReserveCeiling subscribedPaidInCapital - existingReserve := by
      rw [← hRoomEq]
      exact ratMin_le_right _ _
    exact rat_add_le_of_le_sub hLeRoom
  · unfold legalReserveNewBalance
    rw [ratNonNeg_of_nonneg existingReserve hExistNonneg,
        Rat.add_comm existingReserve, Rat.add_sub_cancel]
  · unfold legalReserveDeductible
    exact ratMin_le_left _ _

theorem legalReserve_zero_when_ceiling_reached
    (accountingProfit citExpense subscribedPaidInCapital existingReserve : Rat)
    (hFull : legalReserveCeiling subscribedPaidInCapital ≤ ratNonNeg existingReserve) :
    legalReserveDeductible accountingProfit citExpense subscribedPaidInCapital existingReserve = 0 := by
  have hRoomZero : legalReserveRoom subscribedPaidInCapital existingReserve = 0 := by
    unfold legalReserveRoom
    apply ratNonNeg_of_nonpos
    have h1 : legalReserveCeiling subscribedPaidInCapital - ratNonNeg existingReserve ≤
              ratNonNeg existingReserve - ratNonNeg existingReserve :=
      rat_sub_le_sub_right hFull
    have hzero : ratNonNeg existingReserve - ratNonNeg existingReserve = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    rw [hzero] at h1
    exact h1
  unfold legalReserveDeductible
  rw [hRoomZero]
  have hAnnNonneg : 0 ≤ legalReserveAnnualCap accountingProfit citExpense :=
    Rat.mul_nonneg (by decide +kernel) (ratNonNeg_nonneg _)
  exact Rat.le_antisymm (ratMin_le_right _ _) (ratMin_nonneg _ _ hAnnNonneg Rat.le_refl)

/-! ### 4.2 Customer Warranty Provisions (`Art. 26(1) lit. b)`) & Receivable Impairment Adjustments (`Art. 26(1) lit. c), lit. j), (12)`) -/

/-- `Art. 26(1) lit. b)`: performance warranty provisions for goods delivered / works executed /
    services rendered in the period, capped at the contractual warranty rate. -/
def customerWarrantyProvisionDeductible (recordedProvision deliveredValue contractualRate : Rat) : Rat :=
  ratMin (ratNonNeg recordedProvision) (ratNonNeg deliveredValue * ratNonNeg contractualRate)

structure ReceivableImpairmentInput where
  receivableGrossInclVat : Rat          -- HG 1/2016 pct. 19(3) lit. b): unpaid receivable incl. VAT
  recordedAdjustment : Rat              -- Accounting impairment adjustment recorded
  daysOverdue : Nat                     -- Days past due date (strictly > 270 for lit. c))
  isGuaranteedByThirdParty : Bool       -- Must be false for both lit. c) and lit. j)
  isAffiliatedDebtor : Bool             -- Must be false for both lit. c) and lit. j)
  debtorInBankruptcyOrInsolvency : Bool -- lit. j): declared bankruptcy (LP) or insolvency (NP)
deriving DecidableEq, Repr

/-- Live 2026 receivable impairment adjustment deductibility (`Art. 26(1) lit. c)`, `lit. j)`, `(12)`):
    - `100%` under `lit. j)` if debtor is in declared bankruptcy/insolvency, unguaranteed, non-affiliated.
    - `30%` under `lit. c)` & `(12)` if `daysOverdue > 270`, unguaranteed, non-affiliated.
    - `0` otherwise. -/
def receivableImpairmentDeductible (inp : ReceivableImpairmentInput) : Rat :=
  let base := ratMin (ratNonNeg inp.recordedAdjustment) (ratNonNeg inp.receivableGrossInclVat)
  if inp.isGuaranteedByThirdParty || inp.isAffiliatedDebtor then
    0
  else if inp.debtorInBankruptcyOrInsolvency then
    base
  else if inp.daysOverdue > 270 then
    (30 / 100 : Rat) * base
  else
    0

theorem receivable_270_days_not_eligible (gross adj : Rat) :
    receivableImpairmentDeductible {
      receivableGrossInclVat := gross, recordedAdjustment := adj,
      daysOverdue := 270, isGuaranteedByThirdParty := false,
      isAffiliatedDebtor := false, debtorInBankruptcyOrInsolvency := false } = 0 := by
  unfold receivableImpairmentDeductible
  simp

theorem receivable_271_days_30pct (gross adj : Rat) (hNonneg : 0 ≤ adj) (hLe : adj ≤ gross) :
    receivableImpairmentDeductible {
      receivableGrossInclVat := gross, recordedAdjustment := adj,
      daysOverdue := 271, isGuaranteedByThirdParty := false,
      isAffiliatedDebtor := false, debtorInBankruptcyOrInsolvency := false } =
    (30 / 100 : Rat) * adj := by
  unfold receivableImpairmentDeductible
  have hg : 0 ≤ gross := Rat.le_trans hNonneg hLe
  rw [ratNonNeg_of_nonneg adj hNonneg, ratNonNeg_of_nonneg gross hg]
  have hm : ratMin adj gross = adj := by unfold ratMin; simp [hLe]
  simp [hm]

theorem receivable_bankruptcy_100pct (gross adj : Rat) (hNonneg : 0 ≤ adj) (hLe : adj ≤ gross) :
    receivableImpairmentDeductible {
      receivableGrossInclVat := gross, recordedAdjustment := adj,
      daysOverdue := 30, isGuaranteedByThirdParty := false,
      isAffiliatedDebtor := false, debtorInBankruptcyOrInsolvency := true } = adj := by
  unfold receivableImpairmentDeductible
  have hg : 0 ≤ gross := Rat.le_trans hNonneg hLe
  rw [ratNonNeg_of_nonneg adj hNonneg, ratNonNeg_of_nonneg gross hg]
  have hm : ratMin adj gross = adj := by unfold ratMin; simp [hLe]
  simp [hm]

theorem receivable_affiliated_or_guaranteed_zero (inp : ReceivableImpairmentInput)
    (h : inp.isGuaranteedByThirdParty = true ∨ inp.isAffiliatedDebtor = true) :
    receivableImpairmentDeductible inp = 0 := by
  unfold receivableImpairmentDeductible
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-! ### 4.3 Reserve / Provision Restoration & 2026 Reinvested-Profit Reserve Lockup (`Art. 26(5)-(9^1)`) -/

/-- `Art. 26(5)`: Reduction or cancellation of a previously deducted provision/reserve (including legal reserve)
    is included in taxable income, EXCEPT when taken over intact in a qualifying merger/division. -/
def reserveRestorationTaxableIncome (reducedAmount : Rat) (takenOverInMergerOrDivision : Bool) : Rat :=
  if takenOverInMergerOrDivision then 0 else ratNonNeg reducedAmount

/-- `Art. 26(6)`: Post-2004 fixed-asset revaluation reserve previously deducted via depreciation/disposal
    is taxed concomitantly as an item similar to revenue. -/
def revaluationReserveTaxableConcomitant (depreciatedOrDisposedRevalReserve : Rat) : Rat :=
  ratNonNeg depreciatedOrDisposedRevalReserve

/-- `Art. 26(8)`: Share capital reduction recaptures the previously deducted legal reserve exceeding
    `1/5` of reduced capital, except in reorganizations or utility debt-to-equity conversions. -/
def capitalReductionLegalReserveRecapture (oldDeductedReserve newPaidInCapital : Rat)
    (isReorgOrUtilityException : Bool) : Rat :=
  if isReorgOrUtilityException then 0
  else ratNonNeg (ratNonNeg oldDeductedReserve - legalReserveCeiling newPaidInCapital)

/-- Use destination for `Art. 26(9^1)` (2026 reinvested-profit `Art. 22(5)` tax-facility reserves). -/
inductive FacilityReserveUse where
  | retainedUntilLiquidation
  | capitalIncreaseOrLossCoverage
  | distributionToShareholders
deriving DecidableEq, Repr

/-- `Art. 26(9^1)` (effective FY 2026 & reserves existing on 2025-12-31):
    5-year lockup from year following constitution:
    - Used within 5 years -> `100%` taxed as revenue-like item.
    - Used after 5 years for distribution -> `50%` taxed.
    - Used after 5 years for capital increase / loss coverage -> `0%` taxed.
    - Retained until liquidation -> `0%` taxed. -/
def art26_9_1TaxableAmount (amount : Rat) (yearsHeldAfterConstitution : Nat)
    (useKind : FacilityReserveUse) : Rat :=
  let a := ratNonNeg amount
  match useKind with
  | .retainedUntilLiquidation => 0
  | .capitalIncreaseOrLossCoverage => if yearsHeldAfterConstitution < 5 then a else 0
  | .distributionToShareholders => if yearsHeldAfterConstitution < 5 then a else (50 / 100 : Rat) * a

/-! ## 5. Tax Depreciation (`Art. 28` & `Art. 45(21^3)`) -/

/-- Effective date of `OUG 8/2026` raising `Art. 28(2) lit. b)` entry threshold from 2,500 lei to 5,000 lei. -/
def oug8_2026_EffectiveDay : Day := ymd 2026 2 25

/-- Statutory minimum fiscal entry value for a depreciable fixed asset (`Art. 28(2) lit. b)`):
    `2,500 lei` before `2026-02-25` (HG 276/2013), raised to **`5,000 lei`** from `2026-02-25` (`OUG 8/2026`). -/
def fixedAssetEntryThresholdLei (entryDay : Day) : Rat :=
  if entryDay < oug8_2026_EffectiveDay then 2500 else 5000

/-- Whether a tangible asset is a mandatory depreciable fixed asset under `Art. 28(2)`
    (used in business, entry value `>= threshold`, normal useful life `> 1 year` = `> 12 months`). -/
def isDepreciableFixedAsset (usedInBusiness : Bool) (entryValueLei : Rat)
    (usefulLifeMonths : Nat) (entryDay : Day) : Bool :=
  usedInBusiness &&
  decide (fixedAssetEntryThresholdLei entryDay ≤ entryValueLei) &&
  decide (12 < usefulLifeMonths)

/-- `Art. 45(21^3)` transitional rule: existing fixed assets at `2025-12-31` (or end of modified FY
    ending in 2026) with entry value in `[2,500, 5,000)` are NOT immediately expensed — they continue
    recovering remaining unamortized fiscal value over remaining normal useful life. -/
def art45_21_3TransitionalApplies (entryValueLei : Rat) (existingAtEnd2025 : Bool) : Bool :=
  existingAtEnd2025 && decide (2500 ≤ entryValueLei ∧ entryValueLei < 5000)

theorem oug8_2026_threshold_transition (val : Rat) (hLo : 2500 ≤ val) (hHi : val < 5000) :
    isDepreciableFixedAsset true val 36 (ymd 2026 2 24) = true ∧
    isDepreciableFixedAsset true val 36 (ymd 2026 2 25) = false := by
  have hBef : ymd 2026 2 24 < oug8_2026_EffectiveDay := by decide +kernel
  have hOn  : ¬(ymd 2026 2 25 < oug8_2026_EffectiveDay) := by decide +kernel
  have hNotGe : ¬((5000 : Rat) ≤ val) := Rat.not_le.mpr hHi
  unfold isDepreciableFixedAsset fixedAssetEntryThresholdLei
  simp [hBef, hOn, hLo, hNotGe]

/-- Asset category for `Art. 28(4), (5), (8^1), (9)`. -/
inductive DepreciationAssetCategory where
  | building                  -- Art. 28(5) lit. a): linear ONLY
  | techEquipmentSub21        -- Art. 28(5) lit. b) & (8^1): linear / declining / accelerated / 2026 super-accelerated
  | computersPeripherals      -- Art. 28(5) lit. b): linear / declining / accelerated
  | animalsPlantationsSub24   -- Art. 28(5) lit. c) & (8^1): linear / declining / 2026 super-accelerated
  | patent                    -- Art. 28(9): linear / declining / accelerated
  | software                  -- Art. 28(9): linear / declining over 3 years
  | otherTangible             -- Art. 28(5) lit. c): linear / declining
  | otherIntangible           -- Art. 28(9): linear
  | nonDepreciable            -- Art. 28(4): land, art, goodwill, indefinite-life intangibles
deriving DecidableEq, Repr

/-- Fiscal depreciation methods under `Art. 28(5)-(8^1)`. -/
inductive DepreciationMethod where
  | linear                    -- Art. 28(6)
  | decliningBalance          -- Art. 28(7)
  | accelerated               -- Art. 28(8): up to 50% Year 1
  | superAccelerated2026      -- Art. 28(8^1): up to 65% Year 1 for new sub. 2.1 / 2.4 assets in 2026
deriving DecidableEq, Repr

/-- Whether `method` is statutorily permitted for `cat` under `Art. 28(4), (5), (8^1), (9)`. -/
def depreciationMethodPermitted (cat : DepreciationAssetCategory) (m : DepreciationMethod)
    (isNewCommissionedIn2026 : Bool := false) : Bool :=
  match cat, m with
  | .nonDepreciable, _ => false
  | .building, .linear => true
  | .building, _ => false
  | .techEquipmentSub21, .superAccelerated2026 => isNewCommissionedIn2026
  | .techEquipmentSub21, _ => true
  | .computersPeripherals, .superAccelerated2026 => false
  | .computersPeripherals, _ => true
  | .animalsPlantationsSub24, .linear => true
  | .animalsPlantationsSub24, .decliningBalance => true
  | .animalsPlantationsSub24, .accelerated => false
  | .animalsPlantationsSub24, .superAccelerated2026 => isNewCommissionedIn2026
  | .patent, .superAccelerated2026 => false
  | .patent, _ => true
  | .software, .linear => true
  | .software, .decliningBalance => true
  | .software, _ => false
  | .otherTangible, .linear => true
  | .otherTangible, .decliningBalance => true
  | .otherTangible, _ => false
  | .otherIntangible, .linear => true
  | .otherIntangible, _ => false

theorem buildings_linear_only (m : DepreciationMethod) (b : Bool) :
    depreciationMethodPermitted .building m b = true ↔ m = .linear := by
  cases m <;> simp [depreciationMethodPermitted]

/-- `Art. 28(6)`: Straight-line annual depreciation (`entryValue / lifeYears`). -/
def linearAnnualDepreciation (entryValue : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears = 0 then 0 else ratNonNeg entryValue / (lifeYears : Rat)

/-- `Art. 28(6)`: Straight-line monthly depreciation (`entryValue / (12 * lifeYears)`). -/
def linearMonthlyDepreciation (entryValue : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears = 0 then 0 else ratNonNeg entryValue / ((12 * lifeYears : Nat) : Rat)

/-- `Art. 28(7)` verbatim declining-balance coefficients:
    - `1.5` (`3/2`) for `2 ≤ lifeYears ≤ 5`
    - `2.0` (`2`) for `6 ≤ lifeYears ≤ 10`
    - `2.5` (`5/2`) for `lifeYears > 10`
    - `none` for `lifeYears < 2`. -/
def decliningCoeff (lifeYears : Nat) : Option Rat :=
  if 2 ≤ lifeYears ∧ lifeYears ≤ 5 then some (3 / 2)
  else if 6 ≤ lifeYears ∧ lifeYears ≤ 10 then some 2
  else if 10 < lifeYears then some (5 / 2)
  else none

/-- Year-by-year declining-balance schedule with statutory straight-line switchover
    (`Art. 28(7)` & `HG 1/2016 Titlul II pct. 25`). Total structural recursion on `remYears`. -/
def decliningScheduleAux (declRate : Rat) : Nat → Rat → List Rat
  | 0, _ => []
  | 1, remVal => [remVal]
  | n + 2, remVal =>
      let remYears : Nat := n + 2
      let declAmt := remVal * declRate
      let linAmt := remVal / (remYears : Rat)
      if declAmt ≤ linAmt then
        List.replicate remYears linAmt
      else
        declAmt :: decliningScheduleAux declRate (n + 1) (remVal - declAmt)

/-- Full annual declining-balance depreciation schedule (`Art. 28(7)`). -/
def decliningSchedule (entryValue : Rat) (lifeYears : Nat) : List Rat :=
  match decliningCoeff lifeYears with
  | none => []
  | some k =>
      let declRate := k / (lifeYears : Rat)
      decliningScheduleAux declRate lifeYears (ratNonNeg entryValue)

/-- Exact regression against all 10 years of `HG 1/2016 Titlul II pct. 25`:
    `entryValue = 350,000 lei`, `lifeYears = 10`, `coeff = 2.0` (`declRate = 20%`):
    Years 1–5: `70,000; 56,000; 44,800; 35,840; 28,672`;
    Years 6–10 (linear switchover on `114,688 / 5`): `22,937.6` each; exact sum = `350,000`! -/
theorem hg_pct25_declining_worked_example :
    decliningSchedule 350000 10 =
      [70000, 56000, 44800, 35840, 28672,
       (229376 / 10 : Rat), (229376 / 10 : Rat), (229376 / 10 : Rat),
       (229376 / 10 : Rat), (229376 / 10 : Rat)] ∧
    ratSum (decliningSchedule 350000 10) = 350000 := by
  decide +kernel

/-- `Art. 28(8)`: Accelerated depreciation (Year 1 `<= 50%` of entry value, remaining life straight-line). -/
def acceleratedYear1 (entryValue electedY1Rate : Rat) : Rat :=
  ratNonNeg entryValue * ratMin (ratNonNeg electedY1Rate) (50 / 100 : Rat)

def acceleratedSubsequentAnnual (entryValue electedY1Rate : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears ≤ 1 then 0
  else (ratNonNeg entryValue - acceleratedYear1 entryValue electedY1Rate) / ((lifeYears - 1 : Nat) : Rat)

/-- `Art. 28(8^1)` (2026 new): Super-accelerated depreciation (Year 1 `<= 65%` for new 2026 sub. 2.1 / 2.4 assets). -/
def superAccelerated2026Year1 (entryValue electedY1Rate : Rat) : Rat :=
  ratNonNeg entryValue * ratMin (ratNonNeg electedY1Rate) (65 / 100 : Rat)

def superAccelerated2026SubsequentAnnual (entryValue electedY1Rate : Rat) (lifeYears : Nat) : Rat :=
  if lifeYears ≤ 1 then 0
  else (ratNonNeg entryValue - superAccelerated2026Year1 entryValue electedY1Rate) / ((lifeYears - 1 : Nat) : Rat)

/-- Universal conservation theorem for `Art. 28(8)` accelerated depreciation:
    Year 1 + `(lifeYears - 1)` subsequent years recovers `100%` of `entryValue` exactly. -/
theorem accelerated_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    acceleratedYear1 entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * acceleratedSubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue := by
  have hNotLe : ¬(lifeYears ≤ 1) := by omega
  have hRemPos : 0 < lifeYears - 1 := by omega
  have hRemNe : (((lifeYears - 1 : Nat) : Rat)) ≠ 0 := by
    intro h0
    have hlt : (0 : Rat) < ((lifeYears - 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hRemPos
    rw [h0] at hlt
    exact absurd hlt (by decide +kernel)
  unfold acceleratedSubsequentAnnual
  simp only [hNotLe, ↓reduceIte]
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (((lifeYears - 1 : Nat) : Rat)),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hRemNe, Rat.mul_one, rat_add_sub_cancel_left]
  exact ratNonNeg_of_nonneg entryValue hVal

/-- Universal conservation theorem for `Art. 28(8^1)` 2026 super-accelerated depreciation (`<= 65%` Yr 1). -/
theorem superAccelerated2026_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    superAccelerated2026Year1 entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * superAccelerated2026SubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue := by
  have hNotLe : ¬(lifeYears ≤ 1) := by omega
  have hRemPos : 0 < lifeYears - 1 := by omega
  have hRemNe : (((lifeYears - 1 : Nat) : Rat)) ≠ 0 := by
    intro h0
    have hlt : (0 : Rat) < ((lifeYears - 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hRemPos
    rw [h0] at hlt
    exact absurd hlt (by decide +kernel)
  unfold superAccelerated2026SubsequentAnnual
  simp only [hNotLe, ↓reduceIte]
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (((lifeYears - 1 : Nat) : Rat)),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hRemNe, Rat.mul_one, rat_add_sub_cancel_left]
  exact ratNonNeg_of_nonneg entryValue hVal

/-- `Art. 28(12) lit. a)` & `lit. l)`: Fiscal depreciation starts in the month FOLLOWING commissioning,
    except for fixed assets transferred in `Art. 32`/`33` reorganizations (which continue in the transfer month). -/
def depreciationStartYearMonth (commYear : Int) (commMonth : Nat)
    (isReorgContinuation : Bool := false) : Int × Nat :=
  if isReorgContinuation then (commYear, commMonth)
  else if commMonth < 12 then (commYear, commMonth + 1)
  else (commYear + 1, 1)

theorem depreciation_starts_next_month :
    depreciationStartYearMonth 2026 3 = (2026, 4) ∧
    depreciationStartYearMonth 2026 12 = (2027, 1) ∧
    depreciationStartYearMonth 2026 12 true = (2026, 12) := by
  decide +kernel

/-! ### 5.1 M1 Passenger Car Tax Depreciation Cap (`Art. 28(14)` & `HG 1/2016 pct. 27`) -/

/-- `Art. 28(14)`: Statutory monthly tax depreciation cap for M1 passenger cars (`<= 9` seats). -/
def m1CarMonthlyCapLei : Rat := 1500

/-- Statutory exceptions from the 1,500 lei/month M1 car depreciation cap (`Art. 28(14) lit. a)-d)`). -/
inductive M1CarExemptCategory where
  | emergencySecurityCourier                 -- lit. a)
  | salesPurchasingTestDriveDemo             -- lit. b): incl. test drive & demonstrations
  | paidPassengerOrTaxi                      -- lit. c)
  | paidServicesRentalOpLeaseDrivingSchool   -- lit. d): incl. operational leasing
deriving DecidableEq, Repr

/-- Monthly deductible tax depreciation for a passenger vehicle (`Art. 28(14)`). -/
def m1CarMonthlyTaxDepreciation (rawMonthlyDep : Rat) (isM1Max9Seats : Bool)
    (exempt : Option M1CarExemptCategory) : Rat :=
  if isM1Max9Seats && exempt.isNone then
    ratMin (ratNonNeg rawMonthlyDep) m1CarMonthlyCapLei
  else
    ratNonNeg rawMonthlyDep

/-- Monthly non-deductible depreciation excess for an M1 passenger car (`Art. 28(14)`). -/
def m1CarMonthlyNonDeductible (rawMonthlyDep : Rat) (isM1Max9Seats : Bool)
    (exempt : Option M1CarExemptCategory) : Rat :=
  ratNonNeg rawMonthlyDep - m1CarMonthlyTaxDepreciation rawMonthlyDep isM1Max9Seats exempt

/-- `HG 1/2016 Titlul II pct. 27` (implementing `Art. 28(14)`): Upon disposal of a capped M1 car,
    remaining unamortized tax value is deductible up to `1,500 lei * remainingMonths`. -/
def m1CarDisposalDeductibleRemaining (remainingUnamortized : Rat) (remainingMonths : Nat)
    (isM1Max9Seats : Bool) (exempt : Option M1CarExemptCategory) : Rat :=
  if isM1Max9Seats && exempt.isNone then
    ratMin (ratNonNeg remainingUnamortized) (m1CarMonthlyCapLei * (remainingMonths : Rat))
  else
    ratNonNeg remainingUnamortized

theorem m1Car_cap_bound_and_conservation (rawMonthlyDep : Rat) :
    m1CarMonthlyTaxDepreciation rawMonthlyDep true none ≤ 1500 ∧
    m1CarMonthlyTaxDepreciation rawMonthlyDep true none +
      m1CarMonthlyNonDeductible rawMonthlyDep true none = ratNonNeg rawMonthlyDep := by
  constructor
  · unfold m1CarMonthlyTaxDepreciation m1CarMonthlyCapLei
    simp only [Bool.true_and, Option.isNone_none, ↓reduceIte]
    exact ratMin_le_right _ _
  · unfold m1CarMonthlyNonDeductible
    exact rat_add_sub_cancel_left _ _

theorem m1Car_exempt_uncapped (rawMonthlyDep : Rat) (c : M1CarExemptCategory) (h : 0 ≤ rawMonthlyDep) :
    m1CarMonthlyTaxDepreciation rawMonthlyDep true (some c) = rawMonthlyDep := by
  unfold m1CarMonthlyTaxDepreciation
  simp [ratNonNeg_of_nonneg rawMonthlyDep h]

/-! ## 6. Reorganizations (`Arts. 32–33`, `Art. 31(2)`) -/

/-- Reorganization operation type under `Art. 32` (domestic) and `Art. 33` (cross-border EU).
    Note: `Art. 33^1` does NOT exist in Legea 227/2015 (verified in `profitDeep_corpus_sentinels`). -/
inductive ReorgOpKind where
  | merger                 -- Art. 32(1) lit. a) / Art. 33(2) pct. 1
  | totalDivision          -- Art. 32(1) lit. b) / Art. 33(2) pct. 2
  | partialDivision        -- Art. 32(1) lit. c) / Art. 33(2) pct. 3
  | transferOfAssets       -- Art. 32(1) lit. d) / Art. 33(2) pct. 5
  | exchangeOfShares       -- Art. 32(1) lit. e) / Art. 33(2) pct. 6
  | seOrSceSeatTransfer    -- Art. 33(1) lit. b), (11): EU SE / SCE registered office transfer
deriving DecidableEq, Repr

inductive ReorgJurisdiction where
  | domesticRO             -- Art. 32 (between Romanian legal persons)
  | crossBorderEU          -- Art. 33 (EU Merger Directive 2009/133/CE)
deriving DecidableEq, Repr

structure ReorgInput where
  txnId : Nat
  opKind : ReorgOpKind
  jurisdiction : ReorgJurisdiction
  cashBootRatio : Rat              -- Must be <= 10% (1/10) for merger / division / share exchange
  assetsRemainInRoPE : Bool        -- Required for cross-border Art. 33(2) pct. 4 & (11) lit. a)
  taxValueContinuity : Bool        -- Required by Art. 32(6), Art. 33(4), (8) lit. c)-d), (11) lit. b)
  isFraudOrTaxEvasion : Option Bool -- Art. 32(7) / Art. 33(12) lit. a): none -> Verdict.ask
  violatesEmployeeRep : Bool := false -- Art. 33(12) lit. b) (cross-border employee representation)
  marketValue : Rat
  taxValue : Rat
  transferredAssetRatio : Rat      -- Ratio in [0, 1] of assets transferred (Art. 31(2) loss split)
  cedentTaxLoss : Rat              -- Unrecovered fiscal loss of cedent (Art. 31(2), Art. 32(6) lit. g), Art. 33(6))
  beneficiaryHoldingInCedent : Rat := 0 -- Art. 32(5), Art. 33(7): > 10% -> cancellation gain exempt
deriving DecidableEq, Repr

structure ReorgResult where
  isTaxNeutral : Bool
  taxableCapitalGainNow : Rat
  beneficiaryTaxValue : Rat
  lossTransferredToBeneficiary : Rat
  lossRetainedByCedent : Rat
  cancellationGainExempt : Bool
deriving DecidableEq, Repr

private def reorgStructurallyEligible (inp : ReorgInput) : Bool :=
  let bootOk := match inp.opKind with
    | .transferOfAssets | .seOrSceSeatTransfer => true
    | _ => decide (inp.cashBootRatio ≤ (10 / 100 : Rat))
  let jurisOk := match inp.jurisdiction, inp.opKind with
    | .domesticRO, .seOrSceSeatTransfer => false
    | .domesticRO, _ => true
    | .crossBorderEU, .exchangeOfShares => !inp.violatesEmployeeRep
    | .crossBorderEU, _ => inp.assetsRemainInRoPE && !inp.violatesEmployeeRep
  bootOk && jurisOk && inp.taxValueContinuity

private def computeReorgResult (inp : ReorgInput) (neutral : Bool) : ReorgResult :=
  let builtInGain := ratNonNeg (inp.marketValue - inp.taxValue)
  let ratio := ratMin (ratNonNeg inp.transferredAssetRatio) 1
  let loss := ratNonNeg inp.cedentTaxLoss
  let (lossToBen, lossRet) :=
    if !neutral then (0, loss)
    else match inp.opKind with
      | .merger | .totalDivision | .seOrSceSeatTransfer =>
          (loss * ratio, 0)
      | .partialDivision | .transferOfAssets =>
          (loss * ratio, loss * (1 - ratio))
      | .exchangeOfShares =>
          (0, loss)
  { isTaxNeutral := neutral
    taxableCapitalGainNow := if neutral then 0 else builtInGain
    beneficiaryTaxValue := if neutral then inp.taxValue else inp.marketValue
    lossTransferredToBeneficiary := lossToBen
    lossRetainedByCedent := lossRet
    cancellationGainExempt := neutral && decide ((10 / 100 : Rat) < inp.beneficiaryHoldingInCedent) }

/-- Evaluate domestic (`Art. 32`) or EU cross-border (`Art. 33`) reorganization tax neutrality,
    tax-value continuity, loss allocation (`Art. 31(2)`), and fraud/evasion exclusion. -/
def evalReorganization (inp : ReorgInput) : Verdict ReorgResult :=
  if !reorgStructurallyEligible inp then
    .value (computeReorgResult inp false)
  else
    match inp.isFraudOrTaxEvasion with
    | some true  => .value (computeReorgResult inp false)
    | some false => .value (computeReorgResult inp true)
    | none =>
        (Verdict.ask (.artificialTransaction inp.txnId)
          (.value (computeReorgResult inp false))
          (.value (computeReorgResult inp true))).collapse

theorem reorg_neutral_defers_gain_and_preserves_basis (inp : ReorgInput)
    (hElig : reorgStructurallyEligible inp = true)
    (hClean : inp.isFraudOrTaxEvasion = some false) :
    evalReorganization inp = .value (computeReorgResult inp true) ∧
    (computeReorgResult inp true).taxableCapitalGainNow = 0 ∧
    (computeReorgResult inp true).beneficiaryTaxValue = inp.taxValue := by
  refine ⟨?_, ?_, ?_⟩
  · unfold evalReorganization; simp [hElig, hClean]
  · unfold computeReorgResult; rfl
  · unfold computeReorgResult; rfl

theorem reorg_fraud_revokes_neutrality (inp : ReorgInput)
    (hFraud : inp.isFraudOrTaxEvasion = some true) :
    evalReorganization inp = .value (computeReorgResult inp false) ∧
    (computeReorgResult inp false).isTaxNeutral = false ∧
    (computeReorgResult inp false).taxableCapitalGainNow = ratNonNeg (inp.marketValue - inp.taxValue) := by
  refine ⟨?_, rfl, rfl⟩
  unfold evalReorganization
  by_cases h : reorgStructurallyEligible inp = true <;> simp [h, hFraud]

/-- `Art. 31(2)` exact loss conservation on partial division / spin-off:
    `lossTransferredToBeneficiary + lossRetainedByCedent = ratNonNeg cedentTaxLoss`. -/
theorem reorg_partial_division_loss_conservation (inp : ReorgInput)
    (hOp : inp.opKind = .partialDivision) :
    (computeReorgResult inp true).lossTransferredToBeneficiary +
    (computeReorgResult inp true).lossRetainedByCedent = ratNonNeg inp.cedentTaxLoss := by
  unfold computeReorgResult
  simp only [hOp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [← Rat.mul_add, rat_add_sub_cancel_left, Rat.mul_one]

/-! ## 7. ATAD Anti-Avoidance Package (`Arts. 40^1–40^5`) -/

/-! ### 7.1 ATAD Definitions (`Art. 40^1`) & Borrowing Cost Limitation (`Art. 40^2`, `Art. 42^5(1)-(2)`) -/

/-- `Art. 40^1 pct. 4`: Associated enterprise threshold (`>= 25%` voting, capital, or profit rights). -/
def isAssociatedEnterprise (votingPct capitalPct profitPct : Rat) : Bool :=
  decide ((25 / 100 : Rat) ≤ votingPct ∨ (25 / 100 : Rat) ≤ capitalPct ∨ (25 / 100 : Rat) ≤ profitPct)

/-- `Art. 40^1 pct. 2`: Exceeding borrowing costs `EBC = max(0, borrowingCosts - interestRevenues)`. -/
def exceedingBorrowingCosts (borrowingCosts interestRevenues : Rat) : Rat :=
  ratNonNeg (borrowingCosts - interestRevenues)

/-- `Art. 40^2(2)` verbatim tax EBITDA base:
    `(accountingRev - accountingExp) - nonTaxableRev + citExpense + ebc + taxDepreciation`. -/
def atadTaxEbitda (accountingRev accountingExp nonTaxableRev citExpense ebc taxDepreciation : Rat) : Rat :=
  (accountingRev - accountingExp) - nonTaxableRev + citExpense + ebc + taxDepreciation

/-- `Art. 40^2(4)` general safe harbor ceiling (`EUR 1,000,000`). -/
def atadGeneralSafeHarborEur : Rat := 1000000

/-- `Art. 40^2(4)` affiliated non-asset-financing sub-ceiling (`EUR 500,000`).
    Verbatim note: enacted inside `Art. 40^2(4)` (not `Art. 40^2(4^1)`). -/
def atadAffiliatedSubCapEur : Rat := 500000

/-- `Art. 40^2(1)` EBITDA deductibility rate (`30%`). -/
def atadEbitdaRate : Rat := 30 / 100

structure AtadBorrowingInput where
  isStandaloneEntity : Bool := false     -- Art. 40^2(5): no group, no associated enterprise, no PE
  isEuPublicInfraProject : Bool := false -- Art. 40^2(6): long-term EU public infrastructure exclusion
  isFinancialInstExemptAffilSubCap : Bool := false -- Art. 40^2(4) final sentence (banks, IFNs, investment firms)
  bnrRateOpt : Option BnrRate            -- BNR EUR/RON rate for last day of quarter / fiscal year
  ebcAffiliatedNonAsset : Rat            -- EBC from affiliated loans NOT financing Art. 18^1(3),(12) / 46^2(2),(7) assets
  ebcOther : Rat                         -- EBC from non-affiliated loans + asset-financing + pre-2024 CF (Art. 45(19))
  accountingRev : Rat
  accountingExp : Rat
  nonTaxableRev : Rat
  citExpense : Rat
  taxDepreciation : Rat
deriving Repr

structure AtadBorrowingResult where
  totalEbc : Rat
  taxEbitda : Rat
  safeHarborDeductible : Rat
  ebitdaDeductible : Rat
  totalDeductible : Rat
  carryforwardTotal : Rat                -- Art. 40^2(7): indefinite carryforward
  carryforwardAffiliated : Rat           -- Art. 40^2(7^1) lit. a), c)
  carryforwardOther : Rat                -- Art. 40^2(7^1) lit. b), c)
deriving DecidableEq, Repr

/-- Exact ATAD borrowing cost limitation (`Art. 40^2(1)-(7^1)`).
    - Standalone entities (`Art. 40^2(5)`) and EU public infrastructure (`Art. 40^2(6)`) short-circuit
      to `100%` deductibility even when `bnrRateOpt = none`.
    - Missing BNR fixing for non-exempt taxpayers returns `Verdict.blocked (.missing [.bnrFixingCloseFY])`.
    - Fiscal group members (`Art. 42^5(1)-(2)`) each apply this rule individually before algebraic summation. -/
def evalAtadBorrowing (inp : AtadBorrowingInput) : Verdict AtadBorrowingResult :=
  let aff := ratNonNeg inp.ebcAffiliatedNonAsset
  let oth := ratNonNeg inp.ebcOther
  let tot := aff + oth
  let ebitda := atadTaxEbitda inp.accountingRev inp.accountingExp inp.nonTaxableRev
                  inp.citExpense tot inp.taxDepreciation
  if inp.isStandaloneEntity || inp.isEuPublicInfraProject then
    .value {
      totalEbc := tot
      taxEbitda := ebitda
      safeHarborDeductible := tot
      ebitdaDeductible := 0
      totalDeductible := tot
      carryforwardTotal := 0
      carryforwardAffiliated := 0
      carryforwardOther := 0 }
  else
    match inp.bnrRateOpt with
    | none => .blocked (.missing [.bnrFixingCloseFY])
    | some bnr =>
        let cap1M := eurToLei atadGeneralSafeHarborEur bnr
        let cap500k := eurToLei atadAffiliatedSubCapEur bnr
        let (affSafe, othSafe) :=
          if inp.isFinancialInstExemptAffilSubCap then
            let aS := ratMin aff cap1M
            (aS, ratMin oth (cap1M - aS))
          else
            let aS := ratMin aff cap500k
            (aS, ratMin oth (cap1M - aS))
        let safeDed := affSafe + othSafe
        let affExcess := aff - affSafe
        let othExcess := oth - othSafe
        let excessBefore30 := affExcess + othExcess
        let ebitdaAllow := if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda
        let ebitdaDed := ratMin excessBefore30 ebitdaAllow
        let totDed := safeDed + ebitdaDed
        let cfTotal := excessBefore30 - ebitdaDed
        let (cfAff, cfOth) :=
          if excessBefore30 = 0 then (0, 0)
          else (cfTotal * (affExcess / excessBefore30), cfTotal * (othExcess / excessBefore30))
        .value {
          totalEbc := tot
          taxEbitda := ebitda
          safeHarborDeductible := safeDed
          ebitdaDeductible := ebitdaDed
          totalDeductible := totDed
          carryforwardTotal := cfTotal
          carryforwardAffiliated := cfAff
          carryforwardOther := cfOth }

/-- Fiscal group consolidation (`Art. 42^5(1)-(2)`): each member computes its individual fiscal result
    (including `Art. 40^2` borrowing limits individually; Romania has NO `Art. 40^2(11)` pooled cap),
    and the group's consolidated fiscal result is the algebraic sum of member fiscal results. -/
def fiscalGroupConsolidatedResult (memberFiscalResults : List Rat) : Rat :=
  ratSum memberFiscalResults

/-- Standalone entity short-circuit (`Art. 40^2(5)`): full EBC deductibility even if BNR quote is missing. -/
theorem atad_standalone_full_deduction_short_circuit (inp : AtadBorrowingInput)
    (hStand : inp.isStandaloneEntity = true) :
    ∃ r, evalAtadBorrowing inp = .value r ∧
      r.totalDeductible = r.totalEbc ∧ r.carryforwardTotal = 0 := by
  unfold evalAtadBorrowing
  simp only [hStand, Bool.true_or, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Universal ATAD conservation theorem (`Art. 40^2(1), (4), (7)`):
    `totalDeductible + carryforwardTotal = totalEbc`, and under `Art. 40^2(7^1)` the split
    carryforward buckets satisfy `carryforwardAffiliated + carryforwardOther = carryforwardTotal`. -/
theorem atad_borrowing_conservation (inp : AtadBorrowingInput) (r : AtadBorrowingResult)
    (hEval : evalAtadBorrowing inp = .value r) :
    r.totalDeductible + r.carryforwardTotal = r.totalEbc ∧
    r.carryforwardAffiliated + r.carryforwardOther = r.carryforwardTotal := by
  unfold evalAtadBorrowing at hEval
  dsimp only at hEval
  split at hEval
  · injection hEval with hEq
    subst hEq
    exact ⟨Rat.add_zero _, Rat.add_zero _⟩
  · cases hBnr : inp.bnrRateOpt with
    | none =>
        rw [hBnr] at hEval
        contradiction
    | some bnr =>
        rw [hBnr] at hEval
        dsimp only at hEval
        injection hEval with hEq
        subst hEq
        dsimp only
        let aff := ratNonNeg inp.ebcAffiliatedNonAsset
        let oth := ratNonNeg inp.ebcOther
        let cap1M := eurToLei atadGeneralSafeHarborEur bnr
        let cap500k := eurToLei atadAffiliatedSubCapEur bnr
        let pair := if inp.isFinancialInstExemptAffilSubCap then
                      (ratMin aff cap1M, ratMin oth (cap1M - ratMin aff cap1M))
                    else
                      (ratMin aff cap500k, ratMin oth (cap1M - ratMin aff cap500k))
        let affSafe := pair.1
        let othSafe := pair.2
        let safeDed := affSafe + othSafe
        let affExcess := aff - affSafe
        let othExcess := oth - othSafe
        let excessBefore30 := affExcess + othExcess
        let ebitda := atadTaxEbitda inp.accountingRev inp.accountingExp inp.nonTaxableRev
                        inp.citExpense (aff + oth) inp.taxDepreciation
        let ebitdaAllow := if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda
        let ebitdaDed := ratMin excessBefore30 ebitdaAllow
        let cfTotal := excessBefore30 - ebitdaDed
        have hSumExcess : safeDed + excessBefore30 = aff + oth := by
          show (affSafe + othSafe) + ((aff - affSafe) + (oth - othSafe)) = aff + oth
          have hA : affSafe + (aff - affSafe) = aff := rat_add_sub_cancel_left _ _
          have hO : othSafe + (oth - othSafe) = oth := rat_add_sub_cancel_left _ _
          calc (affSafe + othSafe) + ((aff - affSafe) + (oth - othSafe))
              = (affSafe + (aff - affSafe)) + (othSafe + (oth - othSafe)) := by
                  rw [Rat.add_assoc, ← Rat.add_assoc othSafe, Rat.add_comm othSafe (aff - affSafe),
                      Rat.add_assoc (aff - affSafe), ← Rat.add_assoc]
            _ = aff + oth := by rw [hA, hO]
        constructor
        · change (safeDed + ebitdaDed) + (excessBefore30 - ebitdaDed) = aff + oth
          calc (safeDed + ebitdaDed) + (excessBefore30 - ebitdaDed)
              = safeDed + (ebitdaDed + (excessBefore30 - ebitdaDed)) := by rw [Rat.add_assoc]
            _ = safeDed + excessBefore30 := by rw [rat_add_sub_cancel_left]
            _ = aff + oth := hSumExcess
        · change (if excessBefore30 = 0 then ((0 : Rat), (0 : Rat))
                  else (cfTotal * (affExcess / excessBefore30), cfTotal * (othExcess / excessBefore30))).1 +
                 (if excessBefore30 = 0 then ((0 : Rat), (0 : Rat))
                  else (cfTotal * (affExcess / excessBefore30), cfTotal * (othExcess / excessBefore30))).2 = cfTotal
          by_cases hEx0 : excessBefore30 = 0
          · have hEbitdaNonneg : 0 ≤ ebitdaAllow := by
              show 0 ≤ if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda
              split
              · exact Rat.le_refl
              · next hn =>
                  exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.not_le.mp hn))
            have hDed0 : ebitdaDed = 0 := by
              show ratMin excessBefore30 ebitdaAllow = 0
              rw [hEx0]
              exact Rat.le_antisymm (ratMin_le_left _ _) (ratMin_nonneg _ _ Rat.le_refl hEbitdaNonneg)
            have hCf0 : cfTotal = 0 := by
              show excessBefore30 - ebitdaDed = 0
              rw [hEx0, hDed0]
              decide +kernel
            simp [hEx0, hCf0, Rat.add_zero]
          · simp only [hEx0, ↓reduceIte]
            rw [← Rat.mul_add, Rat.div_def, Rat.div_def, ← Rat.add_mul]
            change cfTotal * (excessBefore30 * excessBefore30⁻¹) = cfTotal
            rw [Rat.mul_inv_cancel _ hEx0, Rat.mul_one]

/-- Universal negative/zero EBITDA theorem (`Art. 40^2(3)`):
    when `taxEbitda ≤ 0`, `ebitdaDeductible = 0` so only the safe harbor is deductible. -/
theorem atad_nonpositive_ebitda_zero_allowance (inp : AtadBorrowingInput) (r : AtadBorrowingResult)
    (hEval : evalAtadBorrowing inp = .value r)
    (hEbitda : r.taxEbitda ≤ 0) :
    r.ebitdaDeductible = 0 ∧ r.totalDeductible = r.safeHarborDeductible := by
  unfold evalAtadBorrowing at hEval
  dsimp only at hEval
  split at hEval
  · injection hEval with hEq; subst hEq; exact ⟨rfl, rfl⟩
  · cases hBnr : inp.bnrRateOpt with
    | none => rw [hBnr] at hEval; contradiction
    | some bnr =>
        rw [hBnr] at hEval
        dsimp only at hEval
        injection hEval with hEq
        subst hEq
        dsimp only at hEbitda ⊢
        let aff := ratNonNeg inp.ebcAffiliatedNonAsset
        let oth := ratNonNeg inp.ebcOther
        let cap1M := eurToLei atadGeneralSafeHarborEur bnr
        let cap500k := eurToLei atadAffiliatedSubCapEur bnr
        let pair := if inp.isFinancialInstExemptAffilSubCap then
                      (ratMin aff cap1M, ratMin oth (cap1M - ratMin aff cap1M))
                    else
                      (ratMin aff cap500k, ratMin oth (cap1M - ratMin aff cap500k))
        let excessBefore30 := (aff - pair.1) + (oth - pair.2)
        let ebitda := atadTaxEbitda inp.accountingRev inp.accountingExp inp.nonTaxableRev
                        inp.citExpense (aff + oth) inp.taxDepreciation
        have hExNonneg : 0 ≤ excessBefore30 := by
          show 0 ≤ (aff - pair.1) + (oth - pair.2)
          by_cases hFin : inp.isFinancialInstExemptAffilSubCap = true
          · simp only [pair, hFin, ↓reduceIte]
            exact Rat.add_nonneg (rat_sub_nonneg_of_le (ratMin_le_left _ _))
                                 (rat_sub_nonneg_of_le (ratMin_le_left _ _))
          · simp only [pair, hFin]
            exact Rat.add_nonneg (rat_sub_nonneg_of_le (ratMin_le_left _ _))
                                 (rat_sub_nonneg_of_le (ratMin_le_left _ _))
        have hDed0 : ratMin excessBefore30 (if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda) = 0 := by
          have hIf : (if ebitda ≤ 0 then (0 : Rat) else atadEbitdaRate * ebitda) = 0 := by
            split
            · rfl
            · next hn => exact False.elim (hn hEbitda)
          rw [hIf]
          exact Rat.le_antisymm (ratMin_le_right _ _) (ratMin_nonneg _ _ hExNonneg Rat.le_refl)
        refine ⟨hDed0, ?_⟩
        change (pair.1 + pair.2) + ratMin excessBefore30 (if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda) =
               pair.1 + pair.2
        rw [hDed0, Rat.add_zero]

/-- Universal safe-harbor cap theorem (`Art. 40^2(4)`):
    for any non-standalone, non-infra entity with valid BNR rate, `safeHarborDeductible ≤ EUR 1,000,000`
    in RON, and for a pure affiliated non-asset borrower (non-financial), `safeHarborDeductible ≤ EUR 500,000`! -/
theorem atad_safe_harbor_caps (inp : AtadBorrowingInput) (bnr : BnrRate) (r : AtadBorrowingResult)
    (hNoStand : inp.isStandaloneEntity = false)
    (hNoInfra : inp.isEuPublicInfraProject = false)
    (hBnr : inp.bnrRateOpt = some bnr)
    (hEval : evalAtadBorrowing inp = .value r) :
    r.safeHarborDeductible ≤ eurToLei 1000000 bnr ∧
    (inp.isFinancialInstExemptAffilSubCap = false → inp.ebcOther ≤ 0 →
      r.safeHarborDeductible ≤ eurToLei 500000 bnr) := by
  unfold evalAtadBorrowing at hEval
  simp only [hNoStand, hNoInfra, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hBnr] at hEval
  injection hEval with hEq
  subst hEq
  dsimp only
  constructor
  · by_cases hFin : inp.isFinancialInstExemptAffilSubCap = true
    · simp only [hFin, ↓reduceIte]
      exact rat_add_le_of_le_sub (ratMin_le_right _ _)
    · simp only [hFin]
      exact rat_add_le_of_le_sub (ratMin_le_right _ _)
  · intro hNoFin hOthLe
    simp only [hNoFin, Bool.false_eq_true, ↓reduceIte]
    have hOth0 : ratNonNeg inp.ebcOther = 0 := ratNonNeg_of_nonpos _ hOthLe
    rw [hOth0]
    have hCap500Le1M : eurToLei atadAffiliatedSubCapEur bnr ≤ eurToLei atadGeneralSafeHarborEur bnr := by
      unfold eurToLei atadAffiliatedSubCapEur atadGeneralSafeHarborEur
      exact Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.le_of_lt (rat_bnr_pos bnr))
    have hDiffNonneg : 0 ≤ eurToLei atadGeneralSafeHarborEur bnr -
        ratMin (ratNonNeg inp.ebcAffiliatedNonAsset) (eurToLei atadAffiliatedSubCapEur bnr) :=
      rat_sub_nonneg_of_le (Rat.le_trans (ratMin_le_right _ _) hCap500Le1M)
    have hMin0 : ratMin 0 (eurToLei atadGeneralSafeHarborEur bnr -
        ratMin (ratNonNeg inp.ebcAffiliatedNonAsset) (eurToLei atadAffiliatedSubCapEur bnr)) = 0 :=
      Rat.le_antisymm (ratMin_le_left _ _) (ratMin_nonneg _ _ Rat.le_refl hDiffNonneg)
    rw [hMin0, Rat.add_zero]
    exact ratMin_le_right _ _

/-- Formal proof that HG 1/2016 `Titlul II pct. 40^1(5)` is STALE against live 2026 `Art. 40^2(1),(4)`:
    Replaying Society B's exact worked example (50% affiliated loan from Society A, BNR = `4.6`,
    `Rev = 200M`, `Exp = 180M`, `nonTaxRev = 200k`, `CIT = 3.2M`, `EBC = 24.85M`, `Dep = 300k`,
    `taxEBITDA = 48,150,000`):
    - Stale 2018 HG 1/2016 (`EUR 200k` + `10% EBITDA`): safe harbor `920,000`, EBITDA allowance `4,815,000`,
      total deductible `5,735,000`, carryforward `19,115,000`.
    - Live 2026 affiliated non-asset (`EUR 500k` + `30% EBITDA`): safe harbor `2,300,000`,
      EBITDA allowance `14,445,000`, total deductible `16,745,000`, carryforward `8,105,000`.
    - Live 2026 non-affiliated (`EUR 1M` + `30% EBITDA`): safe harbor `4,600,000`,
      EBITDA allowance `14,445,000`, total deductible `19,045,000`, carryforward `5,805,000`. -/
theorem hg_pct40_1_atad_stale_proof :
    let bnr46 : BnrRate := { ron4 := 46000, pos := by decide +kernel }
    let liveAff := evalAtadBorrowing {
      bnrRateOpt := some bnr46,
      ebcAffiliatedNonAsset := 24850000, ebcOther := 0,
      accountingRev := 200000000, accountingExp := 180000000,
      nonTaxableRev := 200000, citExpense := 3200000, taxDepreciation := 300000 }
    let liveNonAff := evalAtadBorrowing {
      bnrRateOpt := some bnr46,
      ebcAffiliatedNonAsset := 0, ebcOther := 24850000,
      accountingRev := 200000000, accountingExp := 180000000,
      nonTaxableRev := 200000, citExpense := 3200000, taxDepreciation := 300000 }
    liveAff = .value {
      totalEbc := 24850000, taxEbitda := 48150000,
      safeHarborDeductible := 2300000, ebitdaDeductible := 14445000,
      totalDeductible := 16745000, carryforwardTotal := 8105000,
      carryforwardAffiliated := 8105000, carryforwardOther := 0 } ∧
    liveNonAff = .value {
      totalEbc := 24850000, taxEbitda := 48150000,
      safeHarborDeductible := 4600000, ebitdaDeductible := 14445000,
      totalDeductible := 19045000, carryforwardTotal := 5805000,
      carryforwardAffiliated := 0, carryforwardOther := 5805000 } := by
  decide +kernel

/-! ### 7.2 ATAD Exit Taxation (`Art. 40^3`) -/

inductive ExitTransferKind where
  | assetsHeadOfficeToForeignPE    -- Art. 40^3(3) lit. a)
  | assetsRoPEToForeign            -- Art. 40^3(3) lit. b)
  | taxResidenceShift              -- Art. 40^3(3) lit. c)
  | roPEBusinessTransfer           -- Art. 40^3(3) lit. d)
deriving DecidableEq, Repr

inductive ExitDestination where
  | euMemberState                  -- Art. 40^3(4): 5-year instalments allowed
  | eeaWithMutualAssistance        -- Art. 40^3(4) & (5): 5-year instalments allowed
  | eeaWithoutMutualAssistance     -- Art. 40^3(5): no 5-year instalments
  | thirdCountry                   -- Non-EU/EEA: no 5-year instalments
deriving DecidableEq, Repr

structure ExitTaxInput where
  transferKind : ExitTransferKind
  destination : ExitDestination
  marketValue : Rat
  taxValue : Rat
  remainsEffectivelyInRoPE : Bool := false              -- Art. 40^3(3) lit. c) exception
  isTemporaryFinanceCollateralUnder12Mo : Bool := false -- Art. 40^3(11): <= 12 months exemption
  inBankruptcyOrLiquidation : Bool := false             -- Art. 40^3(4^4) lit. a)
  hasTaxArrearsOver90dOr20k : Bool := false             -- Art. 40^3(4^1): guarantee trigger
  hasJointLiabilityArt42_10 : Bool := false             -- Art. 40^3(4^2): exempt from guarantee
deriving DecidableEq, Repr

structure ExitTaxResult where
  taxableGain : Rat
  exitLossRecoverableArt31 : Rat
  exitTaxDue : Rat
  instalment5YrEligible : Bool
  guaranteeRequired : Bool
  instalmentSchedule : List Rat                         -- 5 equal annual instalments if eligible, else [exitTaxDue]
deriving DecidableEq, Repr

/-- Evaluate ATAD exit taxation under `Art. 40^3(1)-(11)` (with `Art. 17` 16% rate). -/
def evalExitTax (inp : ExitTaxInput) : ExitTaxResult :=
  let exempt := inp.isTemporaryFinanceCollateralUnder12Mo ||
                (inp.transferKind == .taxResidenceShift && inp.remainsEffectivelyInRoPE)
  if exempt then
    { taxableGain := 0
      exitLossRecoverableArt31 := 0
      exitTaxDue := 0
      instalment5YrEligible := false
      guaranteeRequired := false
      instalmentSchedule := [0] }
  else
    let diff := inp.marketValue - inp.taxValue
    let gain := ratNonNeg diff
    let loss := ratNonNeg (-diff)
    let tax := citRate * gain
    let destOk := inp.destination == .euMemberState || inp.destination == .eeaWithMutualAssistance
    let instElig := destOk && !inp.inBankruptcyOrLiquidation && decide (0 < tax)
    let guarReq := instElig && inp.hasTaxArrearsOver90dOr20k && !inp.hasJointLiabilityArt42_10
    let sched := if instElig then List.replicate 5 (tax / 5) else [tax]
    { taxableGain := gain
      exitLossRecoverableArt31 := loss
      exitTaxDue := tax
      instalment5YrEligible := instElig
      guaranteeRequired := guarReq
      instalmentSchedule := sched }

/-- `Art. 40^3(6)-(7)`: Whether a 5-year exit-tax instalment plan immediately loses validity. -/
def exitInstalmentLosesValidity (assetsSoldOrDisposed retransferredToNonQualifyingThirdCountry
    enteredBankruptcyOrLiquidation : Bool) (daysLateOnInstalment : Nat) : Bool :=
  assetsSoldOrDisposed ||
  retransferredToNonQualifyingThirdCountry ||
  enteredBankruptcyOrLiquidation ||
  decide (90 < daysLateOnInstalment)

/-- Universal theorem: the sum of the 5 equal annual EU/EEA exit-tax instalments equals `exitTaxDue`
    EXACTLY (zero rounding drift), and for immediate payment the 1-element schedule equals `exitTaxDue`. -/
theorem exitTax_instalment_sum_exact (inp : ExitTaxInput) :
    ratSum (evalExitTax inp).instalmentSchedule = (evalExitTax inp).exitTaxDue := by
  unfold evalExitTax
  dsimp only
  split
  · simp [ratSum, Rat.add_zero]
  · dsimp only
    split
    · let tax := citRate * ratNonNeg (inp.marketValue - inp.taxValue)
      show tax / 5 + (tax / 5 + (tax / 5 + (tax / 5 + (tax / 5 + 0)))) = tax
      rw [Rat.add_zero, Rat.div_def]
      have h5 : (5 : Rat) ≠ 0 := by decide +kernel
      have hsum : tax * (5 : Rat)⁻¹ + (tax * (5 : Rat)⁻¹ + (tax * (5 : Rat)⁻¹ +
                  (tax * (5 : Rat)⁻¹ + tax * (5 : Rat)⁻¹))) =
                  tax * (((1 + (1 + (1 + (1 + 1)))) : Rat) * (5 : Rat)⁻¹) := by
        rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add]
        have h1 : (5 : Rat)⁻¹ + ((5 : Rat)⁻¹ + ((5 : Rat)⁻¹ + ((5 : Rat)⁻¹ + (5 : Rat)⁻¹))) =
            ((1 + (1 + (1 + (1 + 1)))) : Rat) * (5 : Rat)⁻¹ := by
          rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        rw [h1]
      rw [hsum]
      have hFive : ((1 + (1 + (1 + (1 + 1)))) : Rat) = (5 : Rat) := by decide +kernel
      rw [hFive, Rat.mul_inv_cancel _ h5, Rat.mul_one]
    · simp [ratSum, Rat.add_zero]

theorem exitTax_temporary_12mo_exempt (inp : ExitTaxInput)
    (hTemp : inp.isTemporaryFinanceCollateralUnder12Mo = true) :
    (evalExitTax inp).exitTaxDue = 0 ∧ (evalExitTax inp).taxableGain = 0 := by
  unfold evalExitTax
  simp [hTemp]

theorem exitTax_third_country_no_instalments (inp : ExitTaxInput)
    (hThird : inp.destination = .thirdCountry) :
    (evalExitTax inp).instalment5YrEligible = false := by
  unfold evalExitTax
  dsimp only
  split
  · rfl
  · simp [hThird]

/-! ### 7.3 ATAD General Anti-Abuse Rule — GAAR (`Art. 40^4`) -/

/-- `Art. 40^4(1)-(3)`: Non-genuine arrangements (undertaken with a main purpose of obtaining a tax
    advantage contrary to the object/purpose of tax law, lacking valid commercial reasons reflecting
    economic reality) are ignored when computing CIT. Uses `Verdict` when genuineness is open. -/
def evalAtadGaar (arrangementId : Nat) (isNonGenuine : Option Bool)
    (taxWithArrangement taxWithoutArrangement : Rat) : Verdict Rat :=
  match isNonGenuine with
  | some true  => .value taxWithoutArrangement
  | some false => .value taxWithArrangement
  | none =>
      (Verdict.ask (.artificialTransaction arrangementId)
        (.value taxWithoutArrangement)
        (.value taxWithArrangement)).collapse

theorem atad_gaar_ignores_non_genuine (id : Nat) (tWith tWithout : Rat) :
    evalAtadGaar id (some true) tWith tWithout = .value tWithout := rfl

theorem atad_gaar_collapses_when_no_tax_advantage (id : Nat) (t : Rat) :
    evalAtadGaar id none t t = .value t := by
  unfold evalAtadGaar
  exact verdict_collapse_same _ _

/-! ### 7.4 Controlled Foreign Companies — CFC (`Art. 40^5`) -/

structure CfcInput where
  entityId : Nat
  directIndirectVotingPct : Rat           -- Art. 40^5(1) lit. a): strictly > 50%
  directIndirectCapitalPct : Rat          -- Art. 40^5(1) lit. a): strictly > 50%
  directIndirectProfitPct : Rat           -- Art. 40^5(1) lit. a): strictly > 50%
  participationShareForInclusion : Rat    -- Art. 40^5(6): proportion included in RO taxpayer base
  foreignActualCitPaid : Rat              -- Art. 40^5(1) lit. b): actual foreign CIT paid
  notionalRomanianCit : Rat               -- Art. 40^5(1) lit. b): hypothetical RO Title II CIT
  totalEntityRevenues : Rat               -- Denominator for Art. 40^5(5) <= 1/3 carve-out
  passiveNonDistributedIncome : Rat       -- Art. 40^5(3) lit. a)-f): passive non-distributed income
  isFinancialUndertaking : Bool := false  -- Art. 40^5(5) lit. b)
  passiveFromRoTaxpayerOrAssoc : Rat := 0 -- Art. 40^5(5) lit. b) numerator
  isEuOrEeaResident : Bool                -- Art. 40^5(4): EU/EEA substantive activity carve-out
  hasSubstantiveEconomicActivity : Option Bool -- Art. 40^5(4): staff, equipment, assets, premises
  previouslyIncludedDistributedProfit : Rat := 0 -- Art. 40^5(9): double-taxation relief
  previouslyIncludedDisposalProceeds : Rat := 0  -- Art. 40^5(10): double-taxation relief
deriving DecidableEq, Repr

structure CfcResult where
  meetsControlTest : Bool
  meetsLowTaxTest : Bool
  exemptUnderOneThirdRule : Bool
  exemptUnderEuSubstance : Bool
  includedPassiveBase : Rat
  grossRoCitOnCfc : Rat
  foreignTaxCreditArt39 : Rat
  netAdditionalRoCit : Rat
  doubleTaxReliefDeduction : Rat          -- Art. 40^5(9)-(10)
deriving DecidableEq, Repr

/-- `Art. 40^5(1) lit. a)`: Strictly `> 50%` direct or indirect voting, capital, or profit rights. -/
def cfcControlTest (votingPct capitalPct profitPct : Rat) : Bool :=
  decide ((1 / 2 : Rat) < votingPct ∨ (1 / 2 : Rat) < capitalPct ∨ (1 / 2 : Rat) < profitPct)

/-- `Art. 40^5(1) lit. b)` verbatim effective-tax test:
    `foreignActualCitPaid < notionalRomanianCit - foreignActualCitPaid`
    (mathematically equivalent to `foreignActualCitPaid < 50% * notionalRomanianCit`, proved below!). -/
def cfcLowTaxTest (foreignActualCitPaid notionalRomanianCit : Rat) : Bool :=
  decide (foreignActualCitPaid < notionalRomanianCit - foreignActualCitPaid)

/-- `Art. 40^5(5)` verbatim carve-out: `<= 1/3` passive income (`lit. a)`) or `<= 1/3` passive income
    from RO taxpayer/associates for financial undertakings (`lit. b)`).
    Verbatim statutory note: Romania's `Art. 40^5(5)` does NOT enact the optional EU ATAD Art. 7(4)
    `EUR 750,000` accounting profit / `EUR 75,000` non-trading de minimis exemption! -/
def cfcOneThirdCarveOut (inp : CfcInput) : Bool :=
  let totalRev := ratNonNeg inp.totalEntityRevenues
  if inp.isFinancialUndertaking then
    decide (3 * ratNonNeg inp.passiveFromRoTaxpayerOrAssoc ≤ totalRev)
  else
    decide (3 * ratNonNeg inp.passiveNonDistributedIncome ≤ totalRev)

private def mkCfcResult (ctrl lowTax oneThird euSub : Bool) (inp : CfcInput) : CfcResult :=
  let relief := ratNonNeg inp.previouslyIncludedDistributedProfit +
                ratNonNeg inp.previouslyIncludedDisposalProceeds
  if ctrl && lowTax && !oneThird && !euSub then
    let share := ratMin (ratNonNeg inp.participationShareForInclusion) 1
    let inclBase := ratNonNeg inp.passiveNonDistributedIncome * share
    let grossCit := citRate * inclBase
    let ftc := ratMin (ratNonNeg inp.foreignActualCitPaid * share) grossCit
    { meetsControlTest := ctrl
      meetsLowTaxTest := lowTax
      exemptUnderOneThirdRule := oneThird
      exemptUnderEuSubstance := euSub
      includedPassiveBase := inclBase
      grossRoCitOnCfc := grossCit
      foreignTaxCreditArt39 := ftc
      netAdditionalRoCit := grossCit - ftc
      doubleTaxReliefDeduction := relief }
  else
    { meetsControlTest := ctrl
      meetsLowTaxTest := lowTax
      exemptUnderOneThirdRule := oneThird
      exemptUnderEuSubstance := euSub
      includedPassiveBase := 0
      grossRoCitOnCfc := 0
      foreignTaxCreditArt39 := 0
      netAdditionalRoCit := 0
      doubleTaxReliefDeduction := relief }

/-- Evaluate CFC inclusion and net Romanian CIT under `Art. 40^5(1)-(11)`.
    When an EU/EEA entity triggers control + low-tax + `> 1/3` passive income and
    `hasSubstantiveEconomicActivity = none`, returns `Verdict.ask` rather than guessing substance. -/
def evalCfc (inp : CfcInput) : Verdict CfcResult :=
  let ctrl := cfcControlTest inp.directIndirectVotingPct inp.directIndirectCapitalPct inp.directIndirectProfitPct
  let lowTax := cfcLowTaxTest inp.foreignActualCitPaid inp.notionalRomanianCit
  let oneThird := cfcOneThirdCarveOut inp
  if !(ctrl && lowTax && !oneThird) then
    .value (mkCfcResult ctrl lowTax oneThird false inp)
  else if !inp.isEuOrEeaResident then
    -- Art. 40^5(4) substantive activity carve-out applies ONLY to EU/EEA jurisdictions
    .value (mkCfcResult ctrl lowTax oneThird false inp)
  else
    match inp.hasSubstantiveEconomicActivity with
    | some true  => .value (mkCfcResult ctrl lowTax oneThird true inp)
    | some false => .value (mkCfcResult ctrl lowTax oneThird false inp)
    | none =>
        (Verdict.ask (.businessPurpose inp.entityId)
          (.value (mkCfcResult ctrl lowTax oneThird true inp))
          (.value (mkCfcResult ctrl lowTax oneThird false inp))).collapse

/-- Exact algebraic equivalence between the verbatim Romanian statutory wording of `Art. 40^5(1) lit. b)`
    (`actual < notional - actual`) and the `< 50%` effective tax rate trigger (`actual < (1/2) * notional`). -/
theorem cfc_lowTax_iff_half_notional (actual notional : Rat) :
    cfcLowTaxTest actual notional = true ↔ actual < (1 / 2 : Rat) * notional := by
  unfold cfcLowTaxTest
  simp only [decide_eq_true_eq]
  have h2pos : (0 : Rat) < 2 := by decide +kernel
  have h2ne : (2 : Rat) ≠ 0 := by decide +kernel
  have hHalf : (1 / 2 : Rat) * 2 = 1 := by decide +kernel
  constructor
  · intro h
    have h1 : actual + actual < (notional - actual) + actual := Rat.add_lt_add_right.mpr h
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    have h2 : actual * 2 = actual + actual := by
      have ht : (2 : Rat) = 1 + 1 := by decide +kernel
      rw [ht, Rat.mul_add, Rat.mul_one]
    have h3 : actual * 2 < ((1 / 2 : Rat) * notional) * 2 := by
      rw [h2, Rat.mul_assoc, Rat.mul_comm notional 2, ← Rat.mul_assoc, hHalf, Rat.one_mul]
      exact h1
    exact Rat.lt_of_mul_lt_mul_right h3 (Rat.le_of_lt h2pos)
  · intro h
    have h1 : actual * 2 < ((1 / 2 : Rat) * notional) * 2 :=
      Rat.mul_lt_mul_of_pos_right h h2pos
    have h2 : actual * 2 = actual + actual := by
      have ht : (2 : Rat) = 1 + 1 := by decide +kernel
      rw [ht, Rat.mul_add, Rat.mul_one]
    rw [h2, Rat.mul_assoc, Rat.mul_comm notional 2, ← Rat.mul_assoc, hHalf, Rat.one_mul] at h1
    have h3 : (actual + actual) + (-actual) < notional + (-actual) :=
      Rat.add_lt_add_right.mpr h1
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h3
    exact h3

/-- Boundary test: exact 50% ownership/voting/profit does NOT trigger `Art. 40^5(1) lit. a)`. -/
theorem cfc_control_boundary_50pct_not_triggered :
    cfcControlTest (1 / 2) (1 / 2) (1 / 2) = false := by
  decide +kernel

/-- Boundary test: effective foreign tax equal to exact 50% of notional Romanian CIT does NOT trigger CFC. -/
theorem cfc_lowTax_boundary_50pct_not_triggered (notional : Rat) :
    cfcLowTaxTest ((1 / 2 : Rat) * notional) notional = false := by
  cases hb : cfcLowTaxTest ((1 / 2 : Rat) * notional) notional with
  | false => rfl
  | true => exact False.elim (Rat.lt_irrefl ((cfc_lowTax_iff_half_notional _ _).mp hb))

/-- EU/EEA substantive activity carve-out (`Art. 40^5(4)`) eliminates CFC inclusion for EU/EEA entities,
    but does NOT apply to third-country entities. -/
theorem cfc_eu_substance_carveOut_and_third_country_contrast :
    let baseCfc (eu : Bool) : CfcInput := {
      entityId := 7,
      directIndirectVotingPct := 80 / 100,
      directIndirectCapitalPct := 80 / 100,
      directIndirectProfitPct := 80 / 100,
      participationShareForInclusion := 80 / 100,
      foreignActualCitPaid := 5000,
      notionalRomanianCit := 16000,
      totalEntityRevenues := 100000,
      passiveNonDistributedIncome := 100000,
      isEuOrEeaResident := eu,
      hasSubstantiveEconomicActivity := some true }
    evalCfc (baseCfc true) = .value {
      meetsControlTest := true, meetsLowTaxTest := true,
      exemptUnderOneThirdRule := false, exemptUnderEuSubstance := true,
      includedPassiveBase := 0, grossRoCitOnCfc := 0,
      foreignTaxCreditArt39 := 0, netAdditionalRoCit := 0,
      doubleTaxReliefDeduction := 0 } ∧
    evalCfc (baseCfc false) = .value {
      meetsControlTest := true, meetsLowTaxTest := true,
      exemptUnderOneThirdRule := false, exemptUnderEuSubstance := false,
      includedPassiveBase := 80000, grossRoCitOnCfc := 12800,
      foreignTaxCreditArt39 := 4000, netAdditionalRoCit := 8800,
      doubleTaxReliefDeduction := 0 } := by
  decide +kernel

/-- Universal CFC net tax non-negativity & foreign tax credit cap (`Art. 40^5(11)` & `Art. 39`). -/
theorem cfc_net_tax_nonneg (inp : CfcInput) (r : CfcResult) (h : evalCfc inp = .value r) :
    0 ≤ r.netAdditionalRoCit ∧ r.netAdditionalRoCit ≤ r.grossRoCitOnCfc := by
  have hMk : ∀ c l o e,
      0 ≤ (mkCfcResult c l o e inp).netAdditionalRoCit ∧
      (mkCfcResult c l o e inp).netAdditionalRoCit ≤ (mkCfcResult c l o e inp).grossRoCitOnCfc := by
    intro c l o e
    unfold mkCfcResult
    split
    · dsimp only
      let share := ratMin (ratNonNeg inp.participationShareForInclusion) 1
      let inclBase := ratNonNeg inp.passiveNonDistributedIncome * share
      let grossCit := citRate * inclBase
      let ftc := ratMin (ratNonNeg inp.foreignActualCitPaid * share) grossCit
      have hShareNonneg : 0 ≤ share := ratMin_nonneg _ _ (ratNonNeg_nonneg _) (by decide +kernel)
      have hGrossNonneg : 0 ≤ grossCit :=
        Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (ratNonNeg_nonneg _) hShareNonneg)
      have hFtcNonneg : 0 ≤ ftc :=
        ratMin_nonneg _ _ (Rat.mul_nonneg (ratNonNeg_nonneg _) hShareNonneg) hGrossNonneg
      constructor
      · exact rat_sub_nonneg_of_le (ratMin_le_right _ _)
      · change grossCit - ftc ≤ grossCit
        have h1 : grossCit - ftc ≤ grossCit - 0 := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
          apply Rat.add_le_add_left.mpr
          have h2 : (-ftc) + ftc ≤ 0 + ftc := by
            rw [Rat.neg_add_cancel, Rat.zero_add]; exact hFtcNonneg
          have h3 : (-ftc) ≤ 0 := by
            have h4 : (-ftc) + ftc + (-ftc) ≤ (0 + ftc) + (-ftc) := Rat.add_le_add_right.mpr h2
            rw [Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add, Rat.add_neg_cancel] at h4
            exact h4
          simpa using h3
        have hsub0 : grossCit - 0 = grossCit := by
          rw [Rat.sub_eq_add_neg]
          have hz : -(0 : Rat) = 0 := by decide +kernel
          rw [hz, Rat.add_zero]
        rw [hsub0] at h1
        exact h1
    · dsimp only
      exact ⟨Rat.le_refl, Rat.le_refl⟩
  unfold evalCfc at h
  dsimp only at h
  split at h
  · injection h with hEq; subst hEq; exact hMk _ _ _ _
  · split at h
    · injection h with hEq; subst hEq; exact hMk _ _ _ _
    · cases hSub : inp.hasSubstantiveEconomicActivity with
      | some b =>
          rw [hSub] at h
          cases b <;> (injection h with hEq; subst hEq; exact hMk _ _ _ _)
      | none =>
          rw [hSub] at h
          unfold Verdict.collapse at h
          dsimp only at h
          split at h
          · injection h with hEq; subst hEq; exact hMk _ _ _ _
          · contradiction

/-! ## 8. Integrated Regression Scenarios (Kernel-Verified via `decide +kernel`) -/

/-- Regression 1: Protocol cap (`2%`), social expenses (`5%` + `1,500 lei/mo/child` + `1,500 lei/scholarship`),
    and IPO `+50%` extra deduction (`Art. 25(3) lit. a)-b), (13)-(14)`). -/
theorem regression_art25_deductibility_suite :
    protocolCap 800000 160000 40000 = 20000 ∧
    protocolDeductible 800000 160000 40000 = 20000 ∧
    protocolNonDeductible 800000 160000 40000 = 20000 ∧
    (evalSocialExpenses {
      salaryExpenseFund := 1000000,
      otherSocialExpenses := 45000,
      earlyEducationPerChildMonths := [2000, 1200], -- capped at 1500 + 1200 = 2700
      privateScholarships := [3000, 1000]           -- capped at 1500 + 1000 = 2500
    }) = {
      socialCap := 50000,
      eligibleBefore5PctCap := 50200,
      totalOutlay := 52200,
      deductible := 50000,
      nonDeductible := 2200 } ∧
    ipoTotalTaxDeduction 200000 true = 300000 := by
  decide +kernel

/-- Regression 2: Legal reserve ceiling (`Art. 26(1) lit. a)`), receivable adjustments (`30%` vs `100%`),
    and 2026 `Art. 26(9^1)` reinvested-profit reserve 5-year lockup. -/
theorem regression_art26_reserves_provisions_suite :
    legalReserveDeductible 500000 80000 100000 15000 = 5000 ∧
    legalReserveNewBalance 500000 80000 100000 15000 = 20000 ∧
    receivableImpairmentDeductible {
      receivableGrossInclVat := 100000, recordedAdjustment := 100000,
      daysOverdue := 271, isGuaranteedByThirdParty := false,
      isAffiliatedDebtor := false, debtorInBankruptcyOrInsolvency := false } = 30000 ∧
    receivableImpairmentDeductible {
      receivableGrossInclVat := 100000, recordedAdjustment := 100000,
      daysOverdue := 60, isGuaranteedByThirdParty := false,
      isAffiliatedDebtor := false, debtorInBankruptcyOrInsolvency := true } = 100000 ∧
    art26_9_1TaxableAmount 100000 3 .distributionToShareholders = 100000 ∧
    art26_9_1TaxableAmount 100000 5 .distributionToShareholders = 50000 ∧
    art26_9_1TaxableAmount 100000 5 .capitalIncreaseOrLossCoverage = 0 := by
  decide +kernel

/-- Regression 3: M1 passenger car 1,500 lei/mo depreciation cap + `Art. 28(8)` / `(8^1)` accelerated &
    2026 super-accelerated depreciation + `Art. 45(21^3)` transitional rule. -/
theorem regression_art28_depreciation_suite :
    m1CarMonthlyTaxDepreciation 2500 true none = 1500 ∧
    m1CarMonthlyNonDeductible 2500 true none = 1000 ∧
    m1CarMonthlyTaxDepreciation 2500 true (some .paidPassengerOrTaxi) = 2500 ∧
    m1CarDisposalDeductibleRemaining 60000 24 true none = 36000 ∧
    acceleratedYear1 100000 (60 / 100) = 50000 ∧
    superAccelerated2026Year1 100000 (70 / 100) = 65000 ∧
    art45_21_3TransitionalApplies 3800 true = true ∧
    art45_21_3TransitionalApplies 5200 true = false := by
  decide +kernel

/-- Regression 4: Reorganizations (`Arts. 32–33`), exit tax 5-year EU instalments (`Art. 40^3`),
    and CFC `<= 1/3` passive carve-out (`Art. 40^5(5)`). -/
theorem regression_reorg_exit_cfc_suite :
    evalReorganization {
      txnId := 1, opKind := .partialDivision, jurisdiction := .domesticRO,
      cashBootRatio := 5 / 100, assetsRemainInRoPE := true, taxValueContinuity := true,
      isFraudOrTaxEvasion := some false, marketValue := 500000, taxValue := 200000,
      transferredAssetRatio := 40 / 100, cedentTaxLoss := 100000,
      beneficiaryHoldingInCedent := 25 / 100 } =
    .value {
      isTaxNeutral := true, taxableCapitalGainNow := 0, beneficiaryTaxValue := 200000,
      lossTransferredToBeneficiary := 40000, lossRetainedByCedent := 60000,
      cancellationGainExempt := true } ∧
    evalExitTax {
      transferKind := .assetsHeadOfficeToForeignPE, destination := .euMemberState,
      marketValue := 1000000, taxValue := 375000 } = {
      taxableGain := 625000, exitLossRecoverableArt31 := 0, exitTaxDue := 100000,
      instalment5YrEligible := true, guaranteeRequired := false,
      instalmentSchedule := [20000, 20000, 20000, 20000, 20000] } ∧
    cfcOneThirdCarveOut {
      entityId := 2, directIndirectVotingPct := 1, directIndirectCapitalPct := 1,
      directIndirectProfitPct := 1, participationShareForInclusion := 1,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 90000, passiveNonDistributedIncome := 30000,
      isEuOrEeaResident := false, hasSubstantiveEconomicActivity := some false } = true := by
  decide +kernel

end RoFiscal.L2.ProfitDeep_SpecA
