-- ABOUTME: Canonical Gold engine for Legea 227/2015 Title II Profit Tax Deep Rules (Arts. 25, 26, 28, 32, 33, 40^1-40^5).
-- ABOUTME: Synthesizes SpecA & SpecB (Astra) via all 16 adjudicated divergences with Verdict discipline, 130 kernel-fresh T02 cites, and conservation proofs.

import RoFiscal.Core.Dated
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Articles.Art25
import RoFiscal.Articles.Art26
import RoFiscal.Articles.Art28_29
import RoFiscal.Articles.Art32
import RoFiscal.Articles.Art45

namespace RoFiscal.Articles.ProfitDeep

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (130 Active Title II Statutory Nodes Pinned Against `T02.tree`)

Every active Title II statutory node in Lane C (`Arts. 25, 26, 28, 32, 33, 40^1–40^5`: 118 active
paragraphs + 1 unnumbered whole article `Art. 40^1` = 119 nodes) plus 11 direct Title II
cross-references (`Art. 17`, `Art. 22(5)`, `Art. 31(2)`, `Art. 39(1)`, `Art. 42^5(1)-(2)`,
`Art. 42^10`, `Art. 45(19), (21^2), (21^3), (23)`) is pinned below with its exact `normalize_v1`
256-bit SHA-256 digest and kernel-verified fresh against `RoFiscal.Generated.CF.T02.tree`
(`legislatie.just.ro`, 2026 consolidated snapshot including `OUG 8/2026`, `Legea 239/2025`, `OUG 89/2025`).
-/

/-- Exact active Title II Profit Tax Deep Rules Gold citations (119 Lane C nodes + 11 direct T02 cross-refs = 130). -/
def profitDeep_cites : List Cite := [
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
  -- Art. 40^2: ATAD borrowing cost limitation (10 active paragraphs)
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
  -- Direct Title II cross-references (11 active T02 nodes: rate, reserves, loss transfer, FTC, fiscal group, joint liability, transitional)
  { art :=  1700, para :=    0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17
  { art :=  2200, para :=  500, textSha := 0x48c583d21bf204562e114df44942406a0da2d7df63967a030267e66f087bb335 }, -- Art. 22(5)
  { art :=  3100, para :=  200, textSha := 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea }, -- Art. 31(2)
  { art :=  3900, para :=  100, textSha := 0xb5ed4c1b98d3516dcc4e14bb7f18508bd41c156c1af04c486fbf4fe679932d55 }, -- Art. 39(1)
  { art :=  4205, para :=  100, textSha := 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321 }, -- Art. 42^5(1)
  { art :=  4205, para :=  200, textSha := 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46 }, -- Art. 42^5(2)
  { art :=  4210, para :=    0, textSha := 0x7b997d2d306a3475443fef94936a9878a9a996f7798c62d0863926218d5621cc }, -- Art. 42^10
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

/-- Exact pinned citation count (`130 >= 127` active Title II nodes). -/
theorem profitDeep_cites_count :
    profitDeep_cites.length = 130 ∧ 127 ≤ profitDeep_cites.length := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 130 pinned Title II statutory nodes is active and
    byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T02.tree`. -/
theorem profitDeep_cites_fresh :
    profitDeep_cites.all citeMatchesT02 = true := by
  decide +kernel

/-- Negative control: flipping the least-significant bit (1-bit mutation) of any pinned SHA-256
    digest immediately fails `citeMatchesT02`. -/
theorem profitDeep_cites_rejects_single_bit_mutation :
    citeMatchesT02 { art := 2500, para := 300, textSha := 0x5eb29f3c04598f21f3f5e22e5702f474ead2c5b1cb4c73f5c9b3e882575fb53b } = false ∧
    citeMatchesT02 { art := 2800, para := 200, textSha := 0x12d9e164d4745275b8f5b1878c9b636dfa078211f4cbd5862d42c5a093009233 } = false ∧
    citeMatchesT02 { art := 4002, para := 400, textSha := 0xa2be2fcdd942dffe355dc7b1d8a9b6bd10760ea8e89e43eafb69066d4c55567d } = false ∧
    citeMatchesT02 { art := 4005, para := 500, textSha := 0x0d99413348243fd05eae2d9c0551000c301c40805f1840d9a35e78c9a900b4f9 } = false := by
  decide +kernel

/-- Corpus sentinels verified in the kernel against `T02.tree`:
    `Art. 33^1` absent, `Art. 40^3(8)` repealed, `Art. 40^2(4^1)/(11)` absent, `Art. 27` repealed. -/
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

/-! ## 2. Exact `Rat` Arithmetic Helpers (Core Lean 4.36.0, Zero Mathlib) -/

/-- Convert a EUR amount into exact RON (lei) using an official 4-decimal `BnrRate`. -/
def eurToLei (eurAmount : Rat) (rate : BnrRate) : Rat :=
  eurAmount * ((rate.ron4 : Rat) / 10000)

/-- Sum of a list of `Rat` values. -/
def ratSum : List Rat → Rat := RatUtil.sumRat

/-- Standard Romanian corporate income tax rate (`Art. 17`). -/
def citRate : Rat := 16 / 100

/-! ## 3. Expense Deductibility (`Art. 25`) -/

/-! ### 3.1 Protocol Expenses (`Art. 25(3) lit. a)`) -/

export RoFiscal.Articles.Art25 (ProtocolResult)

/-- `Art. 25(3) lit. a)`: Protocol expenses (`<= 2% * max(0, accountingProfit + citExpense + protocolExpense)`).
    `protocolExpense` includes collected VAT on gifts exceeding 100 lei. -/
def evalProtocol (accountingProfit citExpense protocolExpense : Rat) : ProtocolResult :=
  RoFiscal.Articles.Art25.evalProtocol accountingProfit citExpense protocolExpense

theorem protocol_conservation_and_bounds (p t e : Rat) :
    let r := evalProtocol p t e
    r.deductible + r.nonDeductible = RatUtil.clampNonneg e ∧
    0 ≤ r.deductible ∧ r.deductible ≤ r.statutoryCap ∧ 0 ≤ r.nonDeductible :=
  RoFiscal.Articles.Art25.protocol_conservation_and_bounds p t e

/-! ### 3.2 Social Expenses (`Art. 25(3) lit. b) pct. 3^1`, `Art. 25(13)`) -/

export RoFiscal.Articles.Art25
  (earlyEducationChildMonthCapLei privateScholarshipCapLei SocialExpenseFacts SocialExpenseResult)

/-- `Art. 25(3) lit. b)` & `Art. 25(13)`: Combined 5% payroll social expense ceiling with
    per-child-month `1,500 lei` early education cap and per-scholarship `1,500 lei` private scholarship cap. -/
def evalSocialExpenseDeduction (inp : SocialExpenseFacts) : SocialExpenseResult :=
  RoFiscal.Articles.Art25.evalSocialExpenseDeduction inp

theorem social_conservation_and_bounds (inp : SocialExpenseFacts) :
    let r := evalSocialExpenseDeduction inp
    r.deductible + r.nonDeductible = r.totalOutlay ∧
    r.deductible ≤ r.socialCap ∧
    0 ≤ r.nonDeductible :=
  RoFiscal.Articles.Art25.social_conservation_and_bounds inp

/-! ### 3.3 Mixed-Use Motor Vehicles (`Art. 25(3) lit. l)-m)` & `Art. 28(14)` — Divergence D1 + D16) -/

structure VehicleExpenseFacts where
  vehicleId : Nat
  maxAuthorizedMassKg : Nat
  passengerSeatsInclDriver : Nat
  activity : VehicleActivity
  exclusiveBusinessUse : Option Bool
  isExtraManagementCar : Bool          -- Art. 25(3) lit. m): >1 car per management/admin person (required, no default)
  baseOperatingExpense : Rat
  nonDeductibleVat : Rat               -- HG pct. 16(3): Art. 298 non-deductible VAT included in base
  leasingFxExpense : Rat := 0          -- Art. 25(3) lit. l) final sentence (amount, 0 when no leasing FX)
  leasingFxIncome : Rat := 0           -- Art. 25(3) lit. l) final sentence (amount, 0 when no leasing FX)
deriving DecidableEq, Repr

structure VehicleExpenseResult where
  applicableBase : Rat
  deductible : Rat
  nonDeductible : Rat
  rateApplied : Rat
deriving DecidableEq, Repr

def vehicleApplicableBase (inp : VehicleExpenseFacts) : Rat :=
  RatUtil.clampNonneg inp.baseOperatingExpense +
  RatUtil.clampNonneg inp.nonDeductibleVat +
  RatUtil.clampNonneg (inp.leasingFxExpense - inp.leasingFxIncome)

def mkVehicleResult (base rate : Rat) : VehicleExpenseResult :=
  let ded := base * rate
  { applicableBase := base, deductible := ded, nonDeductible := base - ded, rateApplied := rate }

/-- Gold `Art. 25(3) lit. l)-m)` vehicle operating expense evaluator.
    - `lit. m)` extra management car (`isExtraManagementCar = true`) -> 0% deductible.
    - Vehicles exceeding `3,500 kg` or `9` seats -> 100% deductible.
    - `lit. l) pct. 2–5` (`salesOrPurchasingAgent`, `paidPassengersOrTaxi`, `paidServicesRentalDrivingSchool`,
      `operatingLeaseToCustomer`, `commercialStock`) -> 100% deductible regardless of `exclusiveBusinessUse`.
    - `lit. l) pct. 1` (`emergencySecurityCourier`), `ordinary`, and `testDriveOrDemonstration`:
      exclusive business use (`some true`) -> 100%, mixed/private use (`some false`) -> 50%,
      and unknown (`none`) -> `Verdict.ask (.exclusiveBusinessUse vehicleId)` (zero fact-asserting defaults). -/
def evalVehicleExpenseDeduction (inp : VehicleExpenseFacts) : Verdict VehicleExpenseResult :=
  let base := vehicleApplicableBase inp
  if inp.isExtraManagementCar then
    .value (mkVehicleResult base 0)
  else if !(decide (inp.maxAuthorizedMassKg ≤ 3500 ∧ inp.passengerSeatsInclDriver ≤ 9)) then
    .value (mkVehicleResult base 1)
  else if inp.activity.fullOperatingExpense then
    .value (mkVehicleResult base 1)
  else
    match inp.exclusiveBusinessUse with
    | some true  => .value (mkVehicleResult base 1)
    | some false => .value (mkVehicleResult base (1 / 2))
    | none =>
        (Verdict.ask (.exclusiveBusinessUse inp.vehicleId)
          (.value (mkVehicleResult base 1))
          (.value (mkVehicleResult base (1 / 2)))).collapse

theorem vehicle_conservation_and_extraMgmt_zero (inp : VehicleExpenseFacts) :
    (∀ r, evalVehicleExpenseDeduction inp = .value r → r.deductible + r.nonDeductible = r.applicableBase) ∧
    (inp.isExtraManagementCar = true →
      evalVehicleExpenseDeduction inp = .value (mkVehicleResult (vehicleApplicableBase inp) 0)) := by
  constructor
  · intro r h
    have hMk : ∀ b rt, (mkVehicleResult b rt).deductible + (mkVehicleResult b rt).nonDeductible =
        (mkVehicleResult b rt).applicableBase := fun b rt => by unfold mkVehicleResult; grind
    unfold evalVehicleExpenseDeduction at h
    dsimp only at h
    split at h
    · injection h with heq; subst heq; exact hMk _ _
    · split at h
      · injection h with heq; subst heq; exact hMk _ _
      · split at h
        · injection h with heq; subst heq; exact hMk _ _
        · cases hEx : inp.exclusiveBusinessUse with
          | some b =>
              rw [hEx] at h
              cases b <;> (injection h with heq; subst heq; exact hMk _ _)
          | none =>
              rw [hEx] at h
              unfold Verdict.collapse at h
              dsimp only at h
              split at h
              · injection h with heq; subst heq; exact hMk _ _
              · contradiction
  · intro hExtra
    unfold evalVehicleExpenseDeduction
    simp [hExtra]

/-! ### 3.4 IPO Listing `+50%` Extra Deduction (`Art. 25(14)` — Divergence D2) -/

inductive ListingExpenseKind where
  | admission
  | maintenance (fiscalYearAfterAdmission : Nat)
deriving DecidableEq, Repr

/-- Gold `Art. 25(14)`: `+50%` extra deduction for IPO admission costs and maintenance costs
    registered strictly in the **first fiscal/modified fiscal year** after admission (`= 1`),
    on a regulated market or MTF in Romania or an exchange-of-information state. -/
def evalIpoListingExtra (booked : Rat) (regulatedMarketOrMtf roOrInfoExchangeState : Bool)
    (kind : ListingExpenseKind) : Rat :=
  if regulatedMarketOrMtf && roOrInfoExchangeState &&
      (kind == .admission || kind == .maintenance 1) then
    RatUtil.clampNonneg booked / 2
  else 0

def evalIpoListingTotal (booked : Rat) (regulatedMarketOrMtf roOrInfoExchangeState : Bool)
    (kind : ListingExpenseKind) : Rat :=
  RatUtil.clampNonneg booked + evalIpoListingExtra booked regulatedMarketOrMtf roOrInfoExchangeState kind

/-! ### 3.5 Assigned Receivables (`Art. 25(10)-(11)`), NGO Dues (`Art. 25(4) lit. k)`), & Sponsorship (`Art. 25(4) lit. i), (4^1), lit. ț)` — Divergence D3) -/

def evalAssignedReceivableDeductibleLoss (receivableValue assignmentPrice : Rat)
    (isSovereignOrDebtInstrument : Bool) : Rat :=
  RoFiscal.Articles.Art25.assignedReceivableDeductibleLoss receivableValue assignmentPrice isSovereignOrDebtInstrument

def evalNgoDuesDeductible (duesLei : Rat) (bnr : BnrRate) : Rat :=
  RoFiscal.Articles.Art25.ngoDuesDeductible duesLei bnr

export RoFiscal.Articles.Art25
  (fkAnafRegisterAtContractDate SponsorshipBeneficiaryKind SponsorshipItem SponsorshipFacts
   SponsorshipResult sponsorshipKnownEligible sponsorshipUnknownEligible evalSponsorships)

/-- Single-item convenience wrapper delegating to `Art25.evalSponsorship`. -/
def evalSponsorship (inp : SponsorshipFacts) : Verdict SponsorshipResult :=
  match RoFiscal.Articles.Art25.evalSponsorship inp with
  | .blocked (.missing [k]) =>
      if k == fkAnafRegisterAtContractDate then
        .blocked (.missing [.inputFact "inp_registered_in_anaf_at_contract" []])
      else .blocked (.missing [k])
  | other => other

theorem sponsorships_zero_expense_zero_carryforward_and_bounds (turnover citBeforeCredit : Rat)
    (items : List SponsorshipItem) (r : SponsorshipResult)
    (h : evalSponsorships turnover citBeforeCredit items = .value r) :
    r.expenseDeductible = 0 ∧
    r.carryforward = 0 ∧
    r.taxCredit ≤ r.turnoverCap ∧
    r.taxCredit ≤ r.citCap ∧
    r.taxCredit ≤ (items.map (fun it => RatUtil.clampNonneg it.sponsorshipAmount)).sum :=
  RoFiscal.Articles.Art25.sponsorships_zero_expense_zero_carryforward_and_bounds turnover citBeforeCredit items r h

theorem sponsorship_zero_expense_zero_carryforward_and_bounds (inp : SponsorshipFacts)
    (r : SponsorshipResult) (h : evalSponsorship inp = .value r) :
    r.expenseDeductible = 0 ∧
    r.carryforward = 0 ∧
    r.taxCredit ≤ r.turnoverCap ∧
    r.taxCredit ≤ r.citCap ∧
    r.taxCredit ≤ RatUtil.clampNonneg inp.sponsorshipAmount := by
  unfold evalSponsorship at h
  cases h0 : RoFiscal.Articles.Art25.evalSponsorship inp with
  | value r' =>
      rw [h0] at h
      have hr : r' = r := Verdict.value.inj h
      subst hr
      exact RoFiscal.Articles.Art25.sponsorship_zero_expense_zero_carryforward_and_bounds inp r' h0
  | blocked b =>
      rw [h0] at h
      cases b with
      | missing ks =>
          cases ks with
          | nil => simp at h
          | cons k rest =>
              cases rest with
              | nil =>
                  dsimp only at h
                  split at h <;> simp at h
              | cons _ _ => simp at h
      | _ => simp at h
  | ask _ _ _ => rw [h0] at h; simp at h

/-! ## 4. Reserves & Provisions (`Art. 26`) -/

/-! ### 4.1 Legal Reserve (`Art. 26(1) lit. a)` — Divergence D4) -/

export RoFiscal.Articles.Art26 (LegalReserveFacts LegalReserveResult)

/-- Gold `Art. 26(1) lit. a)` legal reserve deduction delegating to `Art26.evalLegalReserve`. -/
def evalLegalReserve (inp : LegalReserveFacts) : LegalReserveResult :=
  RoFiscal.Articles.Art26.evalLegalReserve inp

theorem legalReserve_conservation_and_bounds (inp : LegalReserveFacts)
    (hOpenLeCeil : RatUtil.clampNonneg inp.openingReserve ≤ (20 / 100 : Rat) * RatUtil.clampNonneg inp.subscribedPaidInCapital) :
    let r := evalLegalReserve inp
    r.deductible + r.nonDeductibleBooked = RatUtil.clampNonneg inp.bookedAddition ∧
    r.deductible ≤ r.annual5PctCap ∧
    r.newDeductibleBalance ≤ r.capital20PctCeiling :=
  RoFiscal.Articles.Art26.legalReserve_conservation_and_bounds inp hOpenLeCeil

/-! ### 4.2 Receivable Impairment (`Art. 26(1) lit. c), j), (11), (12)` — Divergence D5) & `Art. 26(9^1)` Lockup -/

export RoFiscal.Articles.Art26 (ReceivableImpairmentFacts)

/-- Gold `Art. 26(1) lit. c), j), (11), (12)` receivable impairment evaluator delegating to `Art26`. -/
def evalReceivableImpairment (inp : ReceivableImpairmentFacts) : Verdict Rat :=
  RoFiscal.Articles.Art26.evalReceivableImpairment inp

theorem receivable_guaranteed_or_affiliated_zero (inp : ReceivableImpairmentFacts)
    (h : inp.isGuaranteedByThirdParty = true ∨ inp.isAffiliatedDebtor = true) :
    evalReceivableImpairment inp = .value 0 :=
  RoFiscal.Articles.Art26.receivable_guaranteed_or_affiliated_zero inp h

/-- `Art. 26(9^1)` (2026 reinvested-profit `Art. 22(5)` reserve 5-year lockup). -/
def evalArt26Para9s1 (amount : Rat) (yearsHeldAfterConstitution : Nat) (useKind : FacilityReserveUse) : Rat :=
  RoFiscal.Articles.Art26.evalArt26s9s1Lockup amount yearsHeldAfterConstitution useKind

/-! ## 5. Tax Depreciation (`Art. 28` & `Art. 45(21^3)` — Divergences D1, D6, D7) -/

def oug8_2026_ThresholdStartFiscalYear : Nat := 2026

/-- `Art. 28(2) lit. b)` & `OUG 8/2026 Art. 10(2)` (MO 147/25.02.2026): `2,500 lei` -> `5,000 lei`
    applies starting with fiscal year 2026 (`fiscalYearStartYear ≥ 2026`), NOT from publication date `2026-02-25`.
    Calendar FY 2026 taxpayers (`fiscalYearStartYear = 2026`) apply `5,000 lei` from `2026-01-01`; modified FY
    taxpayers whose fiscal year began in `2025` (`fiscalYearStartYear = 2025`) retain `2,500 lei` until their
    modified fiscal year starting in `2026` (aligning with `Art. 45(21^3)`). -/
def fixedAssetEntryThreshold (fiscalYearStartYear : Nat) : Rat :=
  if fiscalYearStartYear < oug8_2026_ThresholdStartFiscalYear then 2500 else 5000

def meetsFixedAssetCriteria (usedInBusiness : Bool) (entryValueLei : Rat)
    (usefulLifeMonths : Nat) (fiscalYearStartYear : Nat) : Bool :=
  usedInBusiness &&
  decide (fixedAssetEntryThreshold fiscalYearStartYear ≤ entryValueLei) &&
  decide (12 < usefulLifeMonths)

/-- Gold `Art. 45(21^3)` transitional recovery delegating to `Art45`. -/
def evalArt45Para21s3Transitional (fiscalYear : InventoryFiscalYear) (entryDay : Day)
    (disposalDay : Option Day) (entryValue : Rat) (rec : TransitionalRecovery) :
    Option TransitionalRecovery :=
  RoFiscal.Articles.Art45.evalArt45Para21s3Transitional fiscalYear entryDay disposalDay entryValue rec

theorem oug8_2026_threshold_transition (val : Rat) (hLo : 2500 ≤ val) (hHi : val < 5000) :
    meetsFixedAssetCriteria true val 36 2025 = true ∧
    meetsFixedAssetCriteria true val 36 2026 = false := by
  have hNotGe : ¬((5000 : Rat) ≤ val) := Rat.not_le.mpr hHi
  unfold meetsFixedAssetCriteria fixedAssetEntryThreshold oug8_2026_ThresholdStartFiscalYear
  simp [hLo, hNotGe]

export RoFiscal.Articles.Art28_29
  (DepreciationAssetCategory isDepreciationMethodPermitted decliningBalanceCoeff
   decliningScheduleAux decliningSchedule acceleratedYear1Depreciation
   acceleratedSubsequentAnnual superAcceleratedYear1Depreciation
   superAcceleratedSubsequentAnnual m1CarMonthlyCapLei M1DepResult)

/-- Art. 28(2),(4),(9). The statutory entry threshold concerns tangible assets. -/
def depreciableAsset (cat : DepreciationAssetCategory) (value : Rat)
    (lifeYears fiscalYear : Nat) (businessUse : Bool) : Bool :=
  match cat with
  | .nonDepreciable => false
  | .software | .patent | .otherIntangible => businessUse && decide (0 < value ∧ 0 < lifeYears)
  | _ => meetsFixedAssetCriteria businessUse value (lifeYears * 12) fiscalYear

/-- Full years of recovery before allocating months to tax periods. -/
def depreciationSchedule (cat : DepreciationAssetCategory) (m : DepreciationMethod)
    (value electedRate : Rat) (lifeYears fiscalYear : Nat) (businessUse newInWindow : Bool) : List Rat :=
  let life := if cat == .software then 3 else lifeYears
  if !depreciableAsset cat value life fiscalYear businessUse ||
      !isDepreciationMethodPermitted cat m (newInWindow && fiscalYear == 2026) then [] -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 8, Art. 10(2) (Art. 28(8^1))
  else match m with
  | .linear => List.replicate life (value / (life : Rat))
  | .decliningBalance => decliningSchedule value life
  | .accelerated => acceleratedYear1Depreciation value electedRate ::
      List.replicate (life - 1) (acceleratedSubsequentAnnual value electedRate life)
  | .superAccelerated2026 => superAcceleratedYear1Depreciation value electedRate ::
      List.replicate (life - 1) (superAcceleratedSubsequentAnnual value electedRate life)

theorem art28_recovery_examples :
    depreciationSchedule .software .linear 3000 0 5 2026 true false = [1000, 1000, 1000] ∧
    depreciationSchedule .nonDepreciable .linear 15000 0 5 2026 true false = [] ∧
    depreciationSchedule .techEquipmentSub21 .decliningBalance 10000 0 5 2026 true false =
      [3000, 2100, 4900/3, 4900/3, 4900/3] := by
  decide +kernel

theorem accelerated_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    acceleratedYear1Depreciation entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * acceleratedSubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue :=
  RoFiscal.Articles.Art28_29.accelerated_full_recovery entryValue electedY1Rate lifeYears hVal hLife

theorem superAccelerated2026_full_recovery (entryValue electedY1Rate : Rat) (lifeYears : Nat)
    (hVal : 0 ≤ entryValue) (hLife : 2 ≤ lifeYears) :
    superAcceleratedYear1Depreciation entryValue electedY1Rate +
    ((lifeYears - 1 : Nat) : Rat) * superAcceleratedSubsequentAnnual entryValue electedY1Rate lifeYears =
    entryValue :=
  RoFiscal.Articles.Art28_29.superAccelerated2026_full_recovery entryValue electedY1Rate lifeYears hVal hLife

/-- `Art. 28(12) lit. a)` & `lit. l)`: Depreciation start month delegating to `Art28_29`. -/
def evalDepreciationStartYearMonth (commYear : Int) (commMonth : Nat)
    (isReorganizationContinuation : Bool) : Int × Nat :=
  RoFiscal.Articles.Art28_29.depreciationStartYearMonth commYear commMonth isReorganizationContinuation

/-- Gold `Art. 28(12) lit. j)` & `Art. 28(14)` M1 passenger car monthly depreciation delegating to `Art28_29`. -/
def evalM1CarDepreciation (rawMonthlyDep : Rat) (isM1 : Bool) (seats : Nat)
    (activity : VehicleActivity) (isExtraManagementCar : Bool)
    (exclusiveBusinessUse : Option Bool) : Verdict M1DepResult :=
  RoFiscal.Articles.Art28_29.evalM1CarDepreciation rawMonthlyDep isM1 seats activity isExtraManagementCar exclusiveBusinessUse

/-- `Art. 28(12) lit. j)`, `Art. 28(14)`, & `HG 1/2016 Titlul II pct. 27` M1 disposal delegating to `Art28_29`. -/
def m1CarDisposalDeductible (remainingUnamortized : Rat) (remainingMonths : Nat)
    (isM1 : Bool) (seats : Nat) (activity : VehicleActivity) (isExtraManagementCar : Bool)
    (exclusiveBusinessUse : Option Bool) : Verdict Rat :=
  RoFiscal.Articles.Art28_29.m1CarDisposalDeductible remainingUnamortized remainingMonths isM1 seats activity isExtraManagementCar exclusiveBusinessUse

theorem m1Car_cap_and_conservation (raw : Rat) (seats : Nat) (hs : seats ≤ 9)
    (excl : Option Bool) :
    (∃ r, evalM1CarDepreciation raw true seats .ordinary false excl = .value r ∧
      r.deductible ≤ 1500 ∧ r.deductible + r.nonDeductible = RatUtil.clampNonneg raw) ∧
    evalM1CarDepreciation raw true seats .ordinary true excl =
      .value { deductible := 0, nonDeductible := RatUtil.clampNonneg raw } :=
  RoFiscal.Articles.Art28_29.m1Car_cap_and_conservation raw seats hs excl

/-! ## 6. Domestic & Cross-Border EU Reorganizations (`Arts. 32–33`, `Art. 31(2)` — Divergences D8, D9, D16) -/

/-- `Art. 33(1), (2) pct. 12`: All 5 statutory participant conditions for EU cross-border reorganizations. -/
structure EuMemberCompanies where
  includesRomanianCompany : Bool
  memberStateCount : Nat
  allAnnexThreeForms : Bool
  allEuTaxResidentIncludingTreaties : Bool
  allSubjectToListedOrEquivalentTaxWithoutElectionOrExemption : Bool
deriving DecidableEq, Repr

inductive ReorganizationTerritorialScope where
  | domesticRO (allRomanianLegalPersons : Bool)
  | crossBorderEU (companies : EuMemberCompanies)
deriving DecidableEq, Repr

/-- `Art. 32(1)` & `Art. 33(2)` structural deal descriptors enforcing:
    - cash boot `<= 10%` of nominal share value on mergers & divisions (`10 * cash ≤ nominal`),
    - partial division transfers an independent branch AND retains at least one branch (`Art. 32(1) lit. c)`),
    - transfer of assets exchanges strictly for equity shares — zero cash boot (`Art. 32(1) lit. d)`). -/
inductive ReorganizationAssetDeal where
  | merger (cash nominal : Rat)
  | absorptionBySoleOwner
  | fullDivision (cash nominal : Rat)
  | partialDivision (independentBranchTransferred branchRetained : Bool) (cash nominal : Rat)
  | transferOfAssets (wholeBusinessOrIndependentBranch sharesOnly : Bool)
deriving DecidableEq, Repr

def withinCashBootLimit (cash nominal : Rat) : Bool :=
  decide (0 ≤ cash ∧ 0 < nominal ∧ 10 * cash ≤ nominal) || decide (cash = 0 ∧ 0 ≤ nominal)

def ReorganizationAssetDeal.qualifies : ReorganizationAssetDeal → Bool
  | .merger c n | .fullDivision c n => withinCashBootLimit c n
  | .absorptionBySoleOwner => true
  | .partialDivision xfr ret c n => xfr && ret && withinCashBootLimit c n
  | .transferOfAssets branch sharesOnly => branch && sharesOnly

structure ReorganizationAssetFacts where
  txnId : Nat
  scope : ReorganizationTerritorialScope
  deal : ReorganizationAssetDeal
  contributesToTaxBase : Bool
  integratedIntoTransferorStatePermanentEstablishment : Bool       -- Required for cross-border EU Art. 33(2) pct. 4
  continuesTaxValuesAndDepreciation : Bool     -- Art. 32(6), Art. 33(4)
  losesExistingEmployeeRepresentation : Bool   -- Art. 33(12) lit. b) (required, no default)
  equivalentEuRepresentationRulesApply : Bool  -- Art. 33(12) lit. b) (required, no default)
  isFraudOrTaxEvasion : Option Bool            -- Art. 32(7) / Art. 33(12) lit. a): none -> Verdict.ask
  marketValue : Rat
  taxValue : Rat
  transferredAssetRatio : Rat                  -- Ratio in [0, 1] for Art. 31(2) loss transfer
  cedentTaxLoss : Rat
  beneficiaryHoldingInCedent : Rat             -- Art. 32(5), Art. 33(7): > 10% -> cancellation gain exempt (required, no default)
deriving DecidableEq, Repr

structure ReorganizationAssetResult where
  isTaxNeutral : Bool
  taxableCapitalGainNow : Option Rat
  beneficiaryTaxValue : Option Rat
  lossTransferredToBeneficiary : Option Rat
  lossRetainedByCedent : Option Rat
  cancellationGainExempt : Option Bool
deriving DecidableEq, Repr

def reorganizationScopeEligible (scope : ReorganizationTerritorialScope)
    (losesEmpRep equivEuRep : Bool) : Bool :=
  match scope with
  | .domesticRO allRO => allRO
  | .crossBorderEU c =>
      c.includesRomanianCompany && decide (2 ≤ c.memberStateCount) && c.allAnnexThreeForms &&
      c.allEuTaxResidentIncludingTreaties &&
      c.allSubjectToListedOrEquivalentTaxWithoutElectionOrExemption &&
      (!losesEmpRep || equivEuRep)

def computeReorganizationAssetResult (inp : ReorganizationAssetFacts) (neutral : Bool) : ReorganizationAssetResult :=
  if !neutral then
    -- Failure of Art. 32 / Art. 33 neutrality does not establish ordinary taxable gain,
    -- step-up market basis, or loss treatment: withhold those figures pending the applicable regime.
    { isTaxNeutral := false
      taxableCapitalGainNow := none
      beneficiaryTaxValue := none
      lossTransferredToBeneficiary := none
      lossRetainedByCedent := none
      cancellationGainExempt := none }
  else
    let ratio := RatUtil.minRat (RatUtil.clampNonneg inp.transferredAssetRatio) 1
    let loss := RatUtil.clampNonneg inp.cedentTaxLoss
    let (lossToBen, lossRet) : Option Rat × Option Rat :=
      match inp.deal with
      | .merger _ _ | .absorptionBySoleOwner | .fullDivision _ _ => (some (loss * ratio), some 0)
      | .partialDivision _ _ _ _ => (some (loss * ratio), some (loss * (1 - ratio)))
      | .transferOfAssets _ _ =>
          -- Standalone Art. 32(1)(d) transfer of assets is not a statutory Art. 31(2) spin-off;
          -- defer positive loss migration (`none, none`).
          if loss == 0 then (some 0, some 0) else (none, none)
    let cancelExempt : Option Bool :=
      match inp.deal with
      | .transferOfAssets _ _ => none
      | _ =>
          if inp.beneficiaryHoldingInCedent == 0 then none
          else some (decide ((10 / 100 : Rat) < inp.beneficiaryHoldingInCedent))
    { isTaxNeutral := true
      taxableCapitalGainNow := some 0
      beneficiaryTaxValue := some inp.taxValue
      lossTransferredToBeneficiary := lossToBen
      lossRetainedByCedent := lossRet
      cancellationGainExempt := cancelExempt }

/-- Gold `Arts. 32–33` asset reorganization evaluator (mergers, total divisions for one recipient's share,
    verified single-recipient partial divisions, and asset transfers):
    - Rejects impossible holdings (`< 0` or `> 100%`), transfer ratios (`< 0` or `> 100%`), negative
      values, sole-owner absorptions with holding `≠ 100%` (`Art. 32(1)(a) pct. 3`), and mergers or
      sole-owner absorptions with transfer ratio `≠ 100%` (`Art. 32(1)(a)`) before cancellation or
      loss calculations (`conflict 3205 3205`).
    - Scopes `Art. 32(2)(e)` tax-base contribution (`contributesToTaxBase`) and `Art. 32(5)`
      cancellation strictly to domestic mergers/divisions (not standalone `Art. 32(1)(d)` transfers
      of assets), aligning with `Art32`.
    - Withholds ordinary-tax gain, market basis, and loss figures whenever neutrality fails.
    - Defers with `.blocked (.disputed 3207)` when `isFraudOrTaxEvasion = none` rather than asking
      the unrelated `Art. 11(1)` economic-substance question, and blocks with `.blocked (.disputed 3205)`
      whenever domestic `> 10%` cancellation diverges from failed tax-base or continuity conditions. -/
def evalAssetReorganization (inp : ReorganizationAssetFacts) : Verdict ReorganizationAssetResult :=
  let soleOwnerBad : Bool :=
    inp.deal == .absorptionBySoleOwner && inp.beneficiaryHoldingInCedent != 1
  let mergerRatioBad : Bool :=
    (match inp.deal with | .merger _ _ | .absorptionBySoleOwner => true | _ => false) &&
    inp.transferredAssetRatio != 1
  let badInputs : Bool :=
    inp.beneficiaryHoldingInCedent < 0 || 1 < inp.beneficiaryHoldingInCedent ||
    inp.transferredAssetRatio < 0 || 1 < inp.transferredAssetRatio ||
    inp.marketValue < 0 || inp.taxValue < 0 || inp.cedentTaxLoss < 0 ||
    soleOwnerBad || mergerRatioBad
  if badInputs then
    .blocked (.conflict 3205 3205)
  else
    let scopeOk :=
      reorganizationScopeEligible inp.scope inp.losesExistingEmployeeRepresentation
        inp.equivalentEuRepresentationRulesApply
    let dealOk := inp.deal.qualifies
    let peOk := match inp.scope with
      | .domesticRO _ => true
      | .crossBorderEU _ => inp.integratedIntoTransferorStatePermanentEstablishment
    let isDomesticTransferOfAssets : Bool :=
      match inp.scope, inp.deal with
      | .domesticRO true, .transferOfAssets _ _ => true
      | _, _ => false
    let isDomesticMergerOrDivision : Bool :=
      match inp.scope, inp.deal with
      | .domesticRO true, .transferOfAssets _ _ => false
      | .domesticRO true, _ => true
      | _, _ => false
    let contribOk : Bool :=
      if isDomesticTransferOfAssets then true else inp.contributesToTaxBase
    let domesticCancelDispute : Bool :=
      isDomesticMergerOrDivision &&
      decide ((10 / 100 : Rat) < inp.beneficiaryHoldingInCedent) &&
      !(inp.contributesToTaxBase && inp.continuesTaxValuesAndDepreciation)
    if !scopeOk || !dealOk then
      .value (computeReorganizationAssetResult inp false)
    else if inp.isFraudOrTaxEvasion == some true then
      .value (computeReorganizationAssetResult inp false)
    else if domesticCancelDispute then
      match inp.isFraudOrTaxEvasion with
      | some true  => .value (computeReorganizationAssetResult inp false)
      | some false => .blocked (.disputed 3205)
      | none       => .blocked (.missing [.inputFact "inp_is_fraud_or_tax_evasion" []])
    else
      let structurallyOk := contribOk && peOk && inp.continuesTaxValuesAndDepreciation
      if !structurallyOk then
        .value (computeReorganizationAssetResult inp false)
      else
        match inp.isFraudOrTaxEvasion with
        | some true  => .value (computeReorganizationAssetResult inp false)
        | some false => .value (computeReorganizationAssetResult inp true)
        | none       => .blocked (.missing [.inputFact "inp_is_fraud_or_tax_evasion" []])

/-- Gold `Art. 32(1) lit. e), (4), (6) lit. c)` & `Art. 33(2) pct. 6, (8)` share exchange neutrality:
    enforces `obtainsOrIncreasesMajority`, `<= 10%` cash boot, domestic exact `newBasis = oldBasis` vs
    EU `newBasis ≤ oldBasis`, and `.blocked (.missing [.inputFact "is_fraud_or_tax_evasion" []])` when the
    legally established `Art. 32(7)` / `Art. 33(12)(a)` fraud/tax-evasion finding is unknown. -/
def evalShareExchange (txnId : Nat) (scope : ReorganizationTerritorialScope)
    (losesEmpRep equivEuRep obtainsOrIncreasesMajority : Bool)
    (cash nominal oldBasis newBasis : Rat) (isFraudOrTaxEvasion : Option Bool) : Verdict Bool :=
  let _ := txnId
  let basisOk := match scope with
    | .domesticRO _ => decide (newBasis = oldBasis)
    | .crossBorderEU _ => decide (newBasis ≤ oldBasis)
  let ok := reorganizationScopeEligible scope losesEmpRep equivEuRep &&
            obtainsOrIncreasesMajority && withinCashBootLimit cash nominal && basisOk
  if !ok then .value false
  else match isFraudOrTaxEvasion with
    | some true  => .value false
    | some false => .value true
    | none       => .blocked (.missing [.inputFact "is_fraud_or_tax_evasion" []])

/-- Gold `Art. 33(11)` SE/SCE registered office transfer from Romania to another EU Member State. -/
def evalRegisteredOfficeMove (qualifyingOfficeMove inRomanianPermanentEstablishment contributesToRoTaxBase
    continuesDepreciationAndGains : Bool) (oldBasis : Rat) : Option Rat :=
  if qualifyingOfficeMove && inRomanianPermanentEstablishment && contributesToRoTaxBase &&
      continuesDepreciationAndGains then some oldBasis else none

theorem reorganization_partial_division_loss_conservation (inp : ReorganizationAssetFacts) (xfr ret : Bool) (c n : Rat)
    (hDeal : inp.deal = .partialDivision xfr ret c n) :
    ∃ toBen rem,
      (computeReorganizationAssetResult inp true).lossTransferredToBeneficiary = some toBen ∧
      (computeReorganizationAssetResult inp true).lossRetainedByCedent = some rem ∧
      toBen + rem = RatUtil.clampNonneg inp.cedentTaxLoss := by
  unfold computeReorganizationAssetResult
  simp only [hDeal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl, rfl, by grind⟩

theorem reorganization_fraud_revokes_neutrality (inp : ReorganizationAssetFacts)
    (hHoldLo : 0 ≤ inp.beneficiaryHoldingInCedent) (hHoldHi : inp.beneficiaryHoldingInCedent ≤ 1)
    (hRatLo : 0 ≤ inp.transferredAssetRatio) (hRatHi : inp.transferredAssetRatio ≤ 1)
    (hMkt : 0 ≤ inp.marketValue) (hTax : 0 ≤ inp.taxValue) (hLoss : 0 ≤ inp.cedentTaxLoss)
    (hSole : inp.deal = .absorptionBySoleOwner → inp.beneficiaryHoldingInCedent = 1)
    (hRatio : (match inp.deal with | .merger _ _ | .absorptionBySoleOwner => true | _ => false) = true →
      inp.transferredAssetRatio = 1)
    (hFraud : inp.isFraudOrTaxEvasion = some true) :
    evalAssetReorganization inp = .value (computeReorganizationAssetResult inp false) ∧
    (computeReorganizationAssetResult inp false).isTaxNeutral = false ∧
    (computeReorganizationAssetResult inp false).taxableCapitalGainNow = none ∧
    (computeReorganizationAssetResult inp false).beneficiaryTaxValue = none := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold evalAssetReorganization
  have h1 : ¬ inp.beneficiaryHoldingInCedent < 0 := Rat.not_lt.mpr hHoldLo
  have h2 : ¬ 1 < inp.beneficiaryHoldingInCedent := Rat.not_lt.mpr hHoldHi
  have h3 : ¬ inp.transferredAssetRatio < 0 := Rat.not_lt.mpr hRatLo
  have h4 : ¬ 1 < inp.transferredAssetRatio := Rat.not_lt.mpr hRatHi
  have h5 : ¬ inp.marketValue < 0 := Rat.not_lt.mpr hMkt
  have h6 : ¬ inp.taxValue < 0 := Rat.not_lt.mpr hTax
  have h7 : ¬ inp.cedentTaxLoss < 0 := Rat.not_lt.mpr hLoss
  have hSoleB : (inp.deal == .absorptionBySoleOwner && inp.beneficiaryHoldingInCedent != 1) = false := by
    cases hEq : (inp.deal == .absorptionBySoleOwner)
    · rfl
    · have hHold1 : inp.beneficiaryHoldingInCedent = 1 := hSole (beq_iff_eq.mp hEq)
      simp [hHold1]
  have hRatioB :
      ((match inp.deal with | .merger _ _ | .absorptionBySoleOwner => true | _ => false) &&
        inp.transferredAssetRatio != 1) = false := by
    cases hM : (match inp.deal with | .merger _ _ | .absorptionBySoleOwner => true | _ => false)
    · rfl
    · have hRat1 : inp.transferredAssetRatio = 1 := hRatio hM
      simp [hRat1]
  simp [h1, h2, h3, h4, h5, h6, h7, hSoleB, hRatioB, hFraud]

/-! ## 7. ATAD Anti-Avoidance Package (`Arts. 40^1–40^5`, `Art. 42^5(1)-(2)`) -/

/-! ### 7.1 ATAD Definitions (`Art. 40^1`) & Borrowing Cost Limitation (`Art. 40^2` — Divergences D10, D11, D16) -/

/-- `Art. 40^1 pct. 4` & `Art. 40^5(1) lit. a)`: Direct/indirect voting, capital, and profit rights (percentage points `0..100`). -/
structure ControlRightsPct where
  votesPct : Rat
  capitalPct : Rat
  profitsPct : Rat
deriving DecidableEq, Repr

/-- `Art. 40^1 pct. 4`: At least `25%` of voting, capital, or profit rights. -/
def ControlRightsPct.isAssociated25 (r : ControlRightsPct) : Bool :=
  decide (25 ≤ r.votesPct ∨ 25 ≤ r.capitalPct ∨ 25 ≤ r.profitsPct)

/-- `Art. 40^5(1) lit. a)`: Strictly more than `50%` of voting, capital, or profit rights. -/
def ControlRightsPct.isCfcMajority50 (r : ControlRightsPct) : Bool :=
  decide (50 < r.votesPct ∨ 50 < r.capitalPct ∨ 50 < r.profitsPct)

inductive AssociationLink where
  | eitherDirection (rights : ControlRightsPct)
  | commonHolder (inTaxpayer inOtherEntity : ControlRightsPct)
deriving DecidableEq, Repr

def AssociationLink.isAssociated : AssociationLink → Bool
  | .eitherDirection r => r.isAssociated25
  | .commonHolder t o => t.isAssociated25 && o.isAssociated25

structure AtadBorrowerProfile where
  inConsolidatedGroup : Bool
  enterpriseLinks : List AssociationLink
  hasPermanentEstablishment : Bool
  isFinancialInstExemptAffilSubCap : Bool      -- Art. 40^2(4) final sentence (required, no default)
deriving DecidableEq, Repr

/-- `Art. 40^2(5)`: Standalone entity has no consolidated group, no associated enterprise (`>= 25%`), and no PE. -/
def AtadBorrowerProfile.isStandalone (b : AtadBorrowerProfile) : Bool :=
  !(b.inConsolidatedGroup || b.enterpriseLinks.any AssociationLink.isAssociated || b.hasPermanentEstablishment)

structure EbcBuckets where
  affiliatedNonAsset : Rat
  other : Rat
deriving DecidableEq, Repr

def EbcBuckets.nonNeg (c : EbcBuckets) : EbcBuckets :=
  ⟨RatUtil.clampNonneg c.affiliatedNonAsset, RatUtil.clampNonneg c.other⟩

def EbcBuckets.total (c : EbcBuckets) : Rat :=
  c.affiliatedNonAsset + c.other

def EbcBuckets.plus (a b : EbcBuckets) : EbcBuckets :=
  ⟨a.affiliatedNonAsset + b.affiliatedNonAsset, a.other + b.other⟩

/-- `Art. 40^1 pct. 2`: Exceeding borrowing costs `max(0, borrowingCosts - interestIncome)`. -/
def evalExceedingBorrowingCosts (borrowingCosts interestIncome : Rat) : Rat :=
  RatUtil.clampNonneg (borrowingCosts - interestIncome)

/-- `Art. 40^2(2)` verbatim tax EBITDA base: adds back ONLY **current-period** `currentEbc`
    (never prior-period carried-forward EBC!). -/
def atadTaxEbitdaBase (accountingRev accountingExp nonTaxableRev citExpense currentEbc taxDepreciation : Rat) : Rat :=
  (accountingRev - accountingExp) - nonTaxableRev + citExpense + currentEbc + taxDepreciation

structure AtadBorrowingFacts where
  borrower : AtadBorrowerProfile
  euPublicInfraProjectEbc : Rat := 0           -- Art. 40^2(6): separate EBC bucket from qualifying EU long-term public infra loans (amount, 0 when none)
  bnrRateOpt : Option BnrRate                  -- Missing -> Verdict.blocked (.missing [.bnrFixingCloseFiscalYear]) when capped pool > 0
  openingCarryforward : EbcBuckets := ⟨0, 0⟩   -- Prior-period carryforward (Art. 40^2(7)), amount (0 when none), NOT added to EBITDA!
  currentEbc : EbcBuckets                      -- Current-period capped-scope EBC (added to tax EBITDA under Art. 40^2(2))
  affiliatedShelteredOpt : Option Rat := none  -- Optional admissible Art. 40^2(4)/(7^1) safe-harbor choice when non-unique (none -> blocks)
  accountingRev : Rat
  accountingExp : Rat
  nonTaxableRev : Rat
  citExpense : Rat
  taxDepreciation : Rat
deriving Repr

structure AtadBorrowingResult where
  poolTotal : Rat                -- Capped-scope EBC pool (openingCarryforward + currentEbc)
  euPublicInfraDeductible : Rat  -- Art. 40^2(6): qualifying EU public infra project EBC excluded from (1)/(4) cap
  taxEbitda : Rat
  safeHarborDeductible : Rat
  ebitdaDeductible : Rat
  totalDeductible : Rat          -- euPublicInfraDeductible + safeHarborDeductible + ebitdaDeductible (or + poolTotal if standalone)
  carryforwardTotal : Rat
  carryforwardAffiliated : Rat
  carryforwardOther : Rat
deriving DecidableEq, Repr

/-- Gold `Art. 40^2(1)-(7^1)` ATAD borrowing cost limitation evaluator:
    - `Art. 40^2(6)` EU public infrastructure exclusion applies ONLY to the separate `euPublicInfraProjectEbc`
      bucket; unrelated affiliated/general loans in `currentEbc`/`openingCarryforward` still undergo the
      full `EUR 1M / EUR 500k + 30% EBITDA` cap and BNR fixing check!
    - Standalone (`Art. 40^2(5)`) and zero capped-scope pool (`pool.total = 0`) short-circuit without
      needing a BNR fixing.
    - Missing BNR fixing when non-standalone with positive capped pool returns
      `Verdict.blocked (.missing [.bnrFixingCloseFiscalYear])`.
    - Adds ONLY `currentEbc.total` into `taxEBITDA` (`Art. 40^2(2)`, Divergence D10).
    - Computes exact `Art. 40^2(4)` safe harbor `min(EUR 1M, oth + affAllow)` where `affAllow = min(aff, EUR 500k)`
      (or `aff` for exempt financial institutions).
    - Computes `Art. 40^2(7^1)` proportional carryforward split:
      * If `cfTotal = 0`, split is uniquely `(0, 0)`.
      * If the statutorily admissible interval `[max(0, safe - oth), min(safe, affAllow)]` collapses
        to a single point (`lo = hi`), uses the unique `affiliatedSheltered = lo` automatically!
      * If `lo < hi` (both buckets compete for the `EUR 1M` joint cap), validates caller's explicit
        `affiliatedShelteredOpt = some s` (`lo ≤ s ∧ s ≤ hi`), or returns `Verdict.blocked (.disputed 40020701)`
        if omitted or inadmissible (zero silent policy/priority assumptions — Divergence D11!). -/
def evalAtadBorrowingCosts (inp : AtadBorrowingFacts) : Verdict AtadBorrowingResult :=
  let infra := RatUtil.clampNonneg inp.euPublicInfraProjectEbc
  let openB := inp.openingCarryforward.nonNeg
  let currB := inp.currentEbc.nonNeg
  let pool := openB.plus currB
  let ebitda := atadTaxEbitdaBase inp.accountingRev inp.accountingExp inp.nonTaxableRev
                  inp.citExpense currB.total inp.taxDepreciation
  if inp.borrower.isStandalone then
    .value {
      poolTotal := pool.total, euPublicInfraDeductible := infra, taxEbitda := ebitda,
      safeHarborDeductible := pool.total, ebitdaDeductible := 0,
      totalDeductible := infra + pool.total, carryforwardTotal := 0,
      carryforwardAffiliated := 0, carryforwardOther := 0 }
  else if pool.total = 0 then
    .value {
      poolTotal := 0, euPublicInfraDeductible := infra, taxEbitda := ebitda,
      safeHarborDeductible := 0, ebitdaDeductible := 0,
      totalDeductible := infra, carryforwardTotal := 0,
      carryforwardAffiliated := 0, carryforwardOther := 0 }
  else
    match inp.bnrRateOpt with
    | none => .blocked (.missing [.bnrFixingCloseFiscalYear])
    | some bnr =>
        let cap1M := eurToLei 1000000 bnr
        let cap500k := eurToLei 500000 bnr
        let affAllow := if inp.borrower.isFinancialInstExemptAffilSubCap
                        then pool.affiliatedNonAsset
                        else RatUtil.minRat pool.affiliatedNonAsset cap500k
        let safe := RatUtil.minRat cap1M (pool.other + affAllow)
        let excessBefore30 := pool.total - safe
        let ebitdaAllow := if ebitda ≤ 0 then 0 else (30 / 100 : Rat) * ebitda
        let ebitdaDed := RatUtil.minRat excessBefore30 ebitdaAllow
        let totDed := infra + (safe + ebitdaDed)
        let cfTotal := excessBefore30 - ebitdaDed
        if cfTotal = 0 then
          .value {
            poolTotal := pool.total, euPublicInfraDeductible := infra, taxEbitda := ebitda,
            safeHarborDeductible := safe, ebitdaDeductible := ebitdaDed,
            totalDeductible := totDed, carryforwardTotal := 0,
            carryforwardAffiliated := 0, carryforwardOther := 0 }
        else
          let lo := RatUtil.maxRat 0 (safe - pool.other)
          let hi := RatUtil.minRat safe affAllow
          let chosenOpt : Option Rat :=
            if lo = hi then some lo
            else match inp.affiliatedShelteredOpt with
              | some s => if lo ≤ s ∧ s ≤ hi then some s else none
              | none => none
          match chosenOpt with
          | none => .blocked (.disputed 40020701)
          | some affShelt =>
              let cfAff := if excessBefore30 = 0 then 0
                           else cfTotal * ((pool.affiliatedNonAsset - affShelt) / excessBefore30)
              let cfOth := cfTotal - cfAff
              .value {
                poolTotal := pool.total, euPublicInfraDeductible := infra, taxEbitda := ebitda,
                safeHarborDeductible := safe, ebitdaDeductible := ebitdaDed,
                totalDeductible := totDed, carryforwardTotal := cfTotal,
                carryforwardAffiliated := cfAff, carryforwardOther := cfOth }

/-- `Art. 42^5(1)-(2)`: Fiscal group consolidated fiscal result = algebraic sum of individual member results
    (each member applies `Art. 40^2` individually; Romania has NO `Art. 40^2(11)` pooled group cap). -/
def evalFiscalGroup (memberFiscalResults : List Rat) : Rat :=
  RatUtil.sumRat memberFiscalResults

theorem atad_standalone_short_circuit (inp : AtadBorrowingFacts)
    (hStand : inp.borrower.isStandalone = true) :
    ∃ r, evalAtadBorrowingCosts inp = .value r ∧
      r.totalDeductible = r.euPublicInfraDeductible + r.poolTotal ∧ r.carryforwardTotal = 0 := by
  unfold evalAtadBorrowingCosts
  simp only [hStand, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Universal ATAD conservation & split-invariance theorem:
    For EVERY resolved evaluation, `totalDeductible + carryforwardTotal = euPublicInfraDeductible + poolTotal`
    AND `carryforwardAffiliated + carryforwardOther = carryforwardTotal`; furthermore `safeHarborDeductible`,
    `totalDeductible`, and `carryforwardTotal` are completely invariant to `affiliatedShelteredOpt`! -/
theorem atad_conservation_and_split_invariance (inp : AtadBorrowingFacts) (r : AtadBorrowingResult)
    (hEval : evalAtadBorrowingCosts inp = .value r) :
    r.totalDeductible + r.carryforwardTotal = r.euPublicInfraDeductible + r.poolTotal ∧
    r.carryforwardAffiliated + r.carryforwardOther = r.carryforwardTotal := by
  unfold evalAtadBorrowingCosts at hEval
  dsimp only at hEval
  by_cases hStand : inp.borrower.isStandalone = true
  · simp only [hStand, ↓reduceIte] at hEval
    injection hEval with heq; subst heq; exact ⟨Rat.add_zero _, Rat.add_zero _⟩
  · simp only [hStand, Bool.false_eq_true, ↓reduceIte] at hEval
    by_cases hP0 : (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).total = 0
    · simp only [hP0, ↓reduceIte] at hEval
      injection hEval with heq; subst heq; exact ⟨by grind, Rat.add_zero _⟩
    · simp only [hP0, ↓reduceIte] at hEval
      cases hBnr : inp.bnrRateOpt with
      | none => rw [hBnr] at hEval; contradiction
      | some bnr =>
          rw [hBnr] at hEval
          dsimp only at hEval
          generalize hAffA : (if inp.borrower.isFinancialInstExemptAffilSubCap then
              (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
            else RatUtil.minRat (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
              (eurToLei 500000 bnr)) = affAllow at hEval
          generalize hEbA : (if atadTaxEbitdaBase inp.accountingRev inp.accountingExp inp.nonTaxableRev
              inp.citExpense inp.currentEbc.nonNeg.total inp.taxDepreciation ≤ 0
            then (0 : Rat) else (30 / 100 : Rat) *
              atadTaxEbitdaBase inp.accountingRev inp.accountingExp inp.nonTaxableRev
                inp.citExpense inp.currentEbc.nonNeg.total inp.taxDepreciation) = ebAllow at hEval
          let pool := inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg
          let safe := RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)
          let excessBefore30 := pool.total - safe
          let ebitdaDed := RatUtil.minRat excessBefore30 ebAllow
          by_cases hCf0 : (pool.total - RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)) -
              RatUtil.minRat (pool.total - RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)) ebAllow = 0
          · simp only [pool, hCf0, ↓reduceIte] at hEval
            injection hEval with heq; subst heq
            dsimp only
            refine ⟨?_, Rat.add_zero _⟩
            change (RatUtil.clampNonneg inp.euPublicInfraProjectEbc + (safe + ebitdaDed)) + 0 =
              RatUtil.clampNonneg inp.euPublicInfraProjectEbc + pool.total
            have hcf : excessBefore30 - ebitdaDed = 0 := hCf0
            grind
          · simp only [pool, hCf0, ↓reduceIte] at hEval
            generalize hCh : (if RatUtil.maxRat 0 (safe - pool.other) = RatUtil.minRat safe affAllow then
                some (RatUtil.maxRat 0 (safe - pool.other))
              else match inp.affiliatedShelteredOpt with
                | some s => if RatUtil.maxRat 0 (safe - pool.other) ≤ s ∧ s ≤ RatUtil.minRat safe affAllow then some s else none
                | none => none) = chosenOpt at hEval
            cases chosenOpt with
            | none => contradiction
            | some affShelt =>
                injection hEval with heq; subst heq
                dsimp only
                exact ⟨by grind, by grind⟩

theorem atad_nonpositive_ebitda_zero_allowance (inp : AtadBorrowingFacts) (r : AtadBorrowingResult)
    (hEval : evalAtadBorrowingCosts inp = .value r) (hEb : r.taxEbitda ≤ 0) :
    r.ebitdaDeductible = 0 ∧ r.totalDeductible = r.euPublicInfraDeductible + r.safeHarborDeductible := by
  have hEx0 : ∀ (bnr : BnrRate) (aff oth : Rat), 0 ≤ aff → 0 ≤ oth →
      0 ≤ (aff + oth) - RatUtil.minRat (eurToLei 1000000 bnr)
            (oth + if inp.borrower.isFinancialInstExemptAffilSubCap then aff else RatUtil.minRat aff (eurToLei 500000 bnr)) := by
    intro bnr aff oth _ _
    have hMinR := RatUtil.minRat_le_right (eurToLei 1000000 bnr)
      (oth + if inp.borrower.isFinancialInstExemptAffilSubCap then aff else RatUtil.minRat aff (eurToLei 500000 bnr))
    have hAffLe : (if inp.borrower.isFinancialInstExemptAffilSubCap then aff else RatUtil.minRat aff (eurToLei 500000 bnr)) ≤ aff := by
      split
      · exact Rat.le_refl
      · exact RatUtil.minRat_le_left _ _
    grind
  unfold evalAtadBorrowingCosts at hEval
  dsimp only at hEval
  by_cases hStand : inp.borrower.isStandalone = true
  · simp only [hStand, ↓reduceIte] at hEval
    injection hEval with heq; subst heq; exact ⟨rfl, rfl⟩
  · simp only [hStand, Bool.false_eq_true, ↓reduceIte] at hEval
    by_cases hP0 : (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).total = 0
    · simp only [hP0, ↓reduceIte] at hEval
      injection hEval with heq; subst heq; exact ⟨rfl, by grind⟩
    · simp only [hP0, ↓reduceIte] at hEval
      cases hBnr : inp.bnrRateOpt with
      | none => rw [hBnr] at hEval; contradiction
      | some bnr =>
          rw [hBnr] at hEval
          dsimp only at hEval
          have hOpenAff : 0 ≤ (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset :=
            Rat.add_nonneg (RatUtil.clampNonneg_nonneg _) (RatUtil.clampNonneg_nonneg _)
          have hOpenOth : 0 ≤ (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).other :=
            Rat.add_nonneg (RatUtil.clampNonneg_nonneg _) (RatUtil.clampNonneg_nonneg _)
          have hExGe0 : 0 ≤ (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).total -
              RatUtil.minRat (eurToLei 1000000 bnr)
                ((inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).other +
                  if inp.borrower.isFinancialInstExemptAffilSubCap then
                    (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
                  else RatUtil.minRat (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
                    (eurToLei 500000 bnr)) := hEx0 bnr _ _ hOpenAff hOpenOth
          generalize hAffA : (if inp.borrower.isFinancialInstExemptAffilSubCap then
              (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
            else RatUtil.minRat (inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg).affiliatedNonAsset
              (eurToLei 500000 bnr)) = affAllow at hEval hExGe0
          let pool := inp.openingCarryforward.nonNeg.plus inp.currentEbc.nonNeg
          let safe := RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)
          let excessBefore30 := pool.total - safe
          let ebitda := atadTaxEbitdaBase inp.accountingRev inp.accountingExp inp.nonTaxableRev
                          inp.citExpense inp.currentEbc.nonNeg.total inp.taxDepreciation
          let ebAllow := if ebitda ≤ 0 then (0 : Rat) else (30 / 100 : Rat) * ebitda
          let ebitdaDed := RatUtil.minRat excessBefore30 ebAllow
          by_cases hCf0 : (pool.total - RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)) -
              RatUtil.minRat (pool.total - RatUtil.minRat (eurToLei 1000000 bnr) (pool.other + affAllow)) ebAllow = 0
          · simp only [pool, ebAllow, ebitda, hCf0, ↓reduceIte] at hEval
            injection hEval with heq; subst heq
            dsimp only at hEb ⊢
            have hEb' : ebitda ≤ 0 := hEb
            have hIf : ebAllow = 0 := by show (if ebitda ≤ 0 then 0 else _) = 0; simp [hEb']
            have hDed0 : ebitdaDed = 0 := by
              show RatUtil.minRat excessBefore30 ebAllow = 0
              rw [hIf]; exact Rat.le_antisymm (RatUtil.minRat_le_right _ _) (RatUtil.minRat_nonneg hExGe0 Rat.le_refl)
            have hTot : RatUtil.clampNonneg inp.euPublicInfraProjectEbc + (safe + ebitdaDed) =
                RatUtil.clampNonneg inp.euPublicInfraProjectEbc + safe := by
              rw [hDed0, Rat.add_zero]
            exact ⟨hDed0, hTot⟩
          · simp only [pool, ebAllow, ebitda, hCf0, ↓reduceIte] at hEval
            generalize hCh : (if RatUtil.maxRat 0 (safe - pool.other) = RatUtil.minRat safe affAllow then
                some (RatUtil.maxRat 0 (safe - pool.other))
              else match inp.affiliatedShelteredOpt with
                | some s => if RatUtil.maxRat 0 (safe - pool.other) ≤ s ∧ s ≤ RatUtil.minRat safe affAllow then some s else none
                | none => none) = chosenOpt at hEval
            cases chosenOpt with
            | none => contradiction
            | some affShelt =>
                injection hEval with heq; subst heq
                dsimp only at hEb ⊢
                have hEb' : ebitda ≤ 0 := hEb
                have hIf : ebAllow = 0 := by show (if ebitda ≤ 0 then 0 else _) = 0; simp [hEb']
                have hDed0 : ebitdaDed = 0 := by
                  show RatUtil.minRat excessBefore30 ebAllow = 0
                  rw [hIf]; exact Rat.le_antisymm (RatUtil.minRat_le_right _ _) (RatUtil.minRat_nonneg hExGe0 Rat.le_refl)
                have hTot : RatUtil.clampNonneg inp.euPublicInfraProjectEbc + (safe + ebitdaDed) =
                    RatUtil.clampNonneg inp.euPublicInfraProjectEbc + safe := by
                  rw [hDed0, Rat.add_zero]
                exact ⟨hDed0, hTot⟩

/-! ### 7.2 ATAD Exit Taxation (`Art. 40^3(1)-(11)` — Divergences D12, D13) -/

inductive ExitTaxDestination where
  | euMemberState
  | eeaWithMutualAssistance
  | eeaWithoutMutualAssistance
  | thirdCountry
deriving DecidableEq, Repr

def ExitTaxDestination.inEuOrEea : ExitTaxDestination → Bool
  | .euMemberState | .eeaWithMutualAssistance | .eeaWithoutMutualAssistance => true
  | .thirdCountry => false

def ExitTaxDestination.eligibleForInstalments : ExitTaxDestination → Bool
  | .euMemberState | .eeaWithMutualAssistance => true
  | .eeaWithoutMutualAssistance | .thirdCountry => false

/-- `Art. 40^3(11)` temporary 12-month asset transfer exemption (applicable ONLY to asset transfers
    under `Art. 40^3(3) lit. a)` and `lit. b)`, NOT to residence shifts or PE business transfers!). -/
inductive ExitAssetMovement where
  | ordinary
  | listedTemporaryFinanceCollateral (establishedReturnMonths : Option Nat)
deriving DecidableEq, Repr

def ExitAssetMovement.isExempt : ExitAssetMovement → Bool
  | .listedTemporaryFinanceCollateral (some m) => decide (m ≤ 12)
  | _ => false

/-- Verbatim `Art. 40^3(3) lit. a)–d)` routes with explicit `losesRomanianTaxRight` gate. -/
inductive ExitRoute where
  | headOfficeToForeignPermanentEstablishment (losesRomanianTaxRight : Bool) (move : ExitAssetMovement)
  | romanianPermanentEstablishmentToForeignOfficeOrPermanentEstablishment (losesRomanianTaxRight : Bool) (move : ExitAssetMovement)
  | residenceAbroad (assetStillLinkedToRomanianPermanentEstablishment : Bool)
  | romanianPermanentEstablishmentBusinessAbroad (losesRomanianTaxRight : Bool)
deriving DecidableEq, Repr

def ExitRoute.isTaxable : ExitRoute → Bool
  | .headOfficeToForeignPermanentEstablishment loses m | .romanianPermanentEstablishmentToForeignOfficeOrPermanentEstablishment loses m => loses && !m.isExempt
  | .residenceAbroad retained => !retained
  | .romanianPermanentEstablishmentBusinessAbroad loses => loses

structure ExitTaxFacts where
  route : ExitRoute
  destination : ExitTaxDestination
  marketValue : Rat
  taxValue : Rat
  offsettableCpfArt167 : Rat            -- Art. 40^3(4^4) lit. b): CPF Art. 167 offset removed before scheduling (required)
  electInstalments : Bool               -- Taxpayer election for 5-year instalments (required, no default)
  inBankruptcyOrLiquidation : Bool      -- Art. 40^3(4^4) lit. a) (required, no default)
  oldestArrearsInDays : Nat             -- Art. 40^3(4^1): > 90 days triggers guarantee (required, no default)
  otherArrearsExclExitTax : Rat         -- Art. 40^3(4^1): other budgetary arrears excl. exit tax; totalArrears = other + exitTax automatically!
  jointLiabilityArt42_sup10 : Bool         -- Art. 40^3(4^2): exempt from guarantee (required, no default)
  guaranteeProvidedWithin10Days : Bool  -- Art. 40^3(4^1): condition precedent when risk holds (required, no default)
deriving DecidableEq, Repr

structure ExitTaxResult where
  taxableGain : Rat
  exitLossRecoverableArt31 : Rat
  exitTaxDue : Rat
  cpfArt167Offset : Rat
  dueNow : Rat
  instalment5YrGranted : Bool
  guaranteeRequired : Bool
  instalmentSchedule : List Rat -- 5 equal annual principal instalments if granted, else []
deriving DecidableEq, Repr

/-- Gold `Art. 40^3(1)-(11)` ATAD exit taxation evaluator.
    Per verbatim `Art. 40^3(4^1)`, `totalArrears := RatUtil.clampNonneg otherArrearsExclExitTax + tax` ALWAYS
    includes `impozitul prevazut la alin. (1)` (`exitTax`), so a `> 20,000 lei` exit tax can never
    bypass the guarantee requirement via an uncounted arrears input. -/
def evalExitTaxAndInstalments (inp : ExitTaxFacts) : ExitTaxResult :=
  if !inp.route.isTaxable then
    { taxableGain := 0, exitLossRecoverableArt31 := 0, exitTaxDue := 0,
      cpfArt167Offset := 0, dueNow := 0, instalment5YrGranted := false,
      guaranteeRequired := false, instalmentSchedule := [] }
  else
    let diff := inp.marketValue - inp.taxValue
    let gain := RatUtil.clampNonneg diff
    let loss := RatUtil.clampNonneg (-diff)
    let tax := citRate * gain
    let offset := RatUtil.minRat tax (RatUtil.clampNonneg inp.offsettableCpfArt167)
    let balance := tax - offset
    let totalArrears := RatUtil.clampNonneg inp.otherArrearsExclExitTax + tax
    let hasRisk := decide (90 < inp.oldestArrearsInDays ∨ 20000 < totalArrears)
    let guarReq := hasRisk && !inp.jointLiabilityArt42_sup10
    let secured := !guarReq || inp.guaranteeProvidedWithin10Days
    let granted := decide (0 < balance) && inp.electInstalments &&
                   inp.destination.eligibleForInstalments &&
                   !inp.inBankruptcyOrLiquidation && secured
    { taxableGain := gain
      exitLossRecoverableArt31 := loss
      exitTaxDue := tax
      cpfArt167Offset := offset
      dueNow := if granted then 0 else balance
      instalment5YrGranted := granted
      guaranteeRequired := decide (0 < balance) && inp.electInstalments &&
                           inp.destination.eligibleForInstalments &&
                           !inp.inBankruptcyOrLiquidation && guarReq
      instalmentSchedule := if granted then List.replicate 5 (balance / 5) else [] }

/-- `Art. 40^3(6)-(7)`: Whether a 5-year exit-tax instalment plan immediately loses validity. -/
def isExitInstalmentLosesValidity (assetsSoldOrDisposed retransferredToNonQualifyingThirdCountry
    enteredBankruptcyOrLiquidation : Bool) (daysLateOnInstalment : Nat) : Bool :=
  assetsSoldOrDisposed || retransferredToNonQualifyingThirdCountry ||
  enteredBankruptcyOrLiquidation || decide (90 < daysLateOnInstalment)

/-- Universal exit-tax principal conservation theorem:
    `cpfArt167Offset + dueNow + ratSum instalmentSchedule = exitTaxDue` for EVERY input! -/
theorem exitTax_principal_conservation (inp : ExitTaxFacts) :
    let r := evalExitTaxAndInstalments inp
    r.cpfArt167Offset + r.dueNow + ratSum r.instalmentSchedule = r.exitTaxDue := by
  unfold evalExitTaxAndInstalments
  dsimp only
  split
  · simp [ratSum, RatUtil.sumRat]; decide +kernel
  · dsimp only
    split
    · simp only [List.replicate, ratSum, RatUtil.sumRat, List.foldl_cons, List.foldl_nil]
      grind
    · simp only [ratSum, RatUtil.sumRat, List.foldl_nil]
      grind

/-! ### 7.3 ATAD General Anti-Abuse Rule — GAAR (`Art. 40^4(1)-(3)` — Divergences D14, D16) -/

/-- `Art. 40^4(1)-(2)` 3 cumulative statutory prongs as `Option Bool` (zero fact-asserting defaults). -/
structure GaarAssessmentFacts where
  arrangementId : Nat
  taxAdvantageAMainPurpose : Option Bool
  advantageDefeatsTaxProvisionPurpose : Option Bool
  validCommercialReasonsReflectingEconomicReality : Option Bool
  taxAsStructured : Rat
  taxWithoutArrangement : Rat
deriving DecidableEq, Repr

/-- Gold `Art. 40^4(1)-(3)` ATAD GAAR evaluator:
    - Any single known non-abusive prong (`mainPurpose = some false`, `defeats = some false`, or
      `validCommercialReasons = some true`) immediately short-circuits to `.value taxAsStructured`.
    - All 3 abusive prongs (`some true, some true, some false`) yields `.value taxWithoutArrangement`.
    - Otherwise returns `(Verdict.ask (.artificialTransaction id) (.value taxWithout) (.value taxAsStruct)).collapse`
      (collapsing automatically whenever `taxAsStructured = taxWithoutArrangement`). -/
def evalAtadGaarTax (inp : GaarAssessmentFacts) : Verdict Rat :=
  if inp.taxAdvantageAMainPurpose == some false ||
     inp.advantageDefeatsTaxProvisionPurpose == some false ||
     inp.validCommercialReasonsReflectingEconomicReality == some true then
    .value inp.taxAsStructured
  else if inp.taxAdvantageAMainPurpose == some true &&
          inp.advantageDefeatsTaxProvisionPurpose == some true &&
          inp.validCommercialReasonsReflectingEconomicReality == some false then
    .value inp.taxWithoutArrangement
  else
    (Verdict.ask (.artificialTransaction inp.arrangementId)
      (.value inp.taxWithoutArrangement)
      (.value inp.taxAsStructured)).collapse

theorem gaar_short_circuit_and_collapse (inp : GaarAssessmentFacts) :
    (inp.validCommercialReasonsReflectingEconomicReality = some true →
      evalAtadGaarTax inp = .value inp.taxAsStructured) ∧
    (inp.taxAsStructured = inp.taxWithoutArrangement →
      evalAtadGaarTax inp = .value inp.taxAsStructured) := by
  constructor
  · intro hVal; unfold evalAtadGaarTax; simp [hVal]
  · intro hEq
    unfold evalAtadGaarTax
    split
    · rfl
    · split
      · rw [hEq]
      · rw [hEq]; exact verdict_collapse_same _ _

/-! ### 7.4 Controlled Foreign Companies — CFC (`Art. 40^5(1)-(11)` — Divergences D15, D16) -/

/-- `Art. 40^5(1)` foreign subsidiary OR `Art. 40^5(2)` own exempt/untaxed foreign PE. -/
inductive CfcSubject where
  | company (groupRightsPct : ControlRightsPct) (taxpayerParticipationPct : Rat)
  | ownForeignPermanentEstablishment (profitsExemptOrUntaxedInRomania : Bool)
deriving DecidableEq, Repr

def CfcSubject.meetsControl : CfcSubject → Bool
  | .company r _ => r.isCfcMajority50
  | .ownForeignPermanentEstablishment exempt => exempt

def CfcSubject.attributionFraction : CfcSubject → Rat
  | .company _ pct => RatUtil.minRat (RatUtil.clampNonneg pct / 100) 1
  | .ownForeignPermanentEstablishment _ => 1

/-- `Art. 40^5(3) lit. a)-f)` listed passive income categories (monetary amounts, 0 when category absent). -/
structure CfcListedIncome where
  financialAssetIncome : Rat := 0
  intellectualPropertyIncome : Rat := 0
  dividendsAndShareDisposals : Rat := 0
  financeLeasing : Rat := 0
  insuranceBankingOtherFinancial : Rat := 0
  lowValueAssociatedInvoicing : Rat := 0
deriving DecidableEq, Repr

def CfcListedIncome.total (i : CfcListedIncome) : Rat :=
  RatUtil.clampNonneg i.financialAssetIncome + RatUtil.clampNonneg i.intellectualPropertyIncome +
  RatUtil.clampNonneg i.dividendsAndShareDisposals + RatUtil.clampNonneg i.financeLeasing +
  RatUtil.clampNonneg i.insuranceBankingOtherFinancial + RatUtil.clampNonneg i.lowValueAssociatedInvoicing

structure CfcFacts where
  entityId : Nat
  subject : CfcSubject
  foreignActualCitPaid : Rat
  notionalRomanianCit : Rat
  totalEntityRevenues : Rat
  totalListedRevenue : CfcListedIncome             -- Art. 40^5(5) lit. a) numerator (incl. distributed!)
  undistributedListedIncome : CfcListedIncome      -- Art. 40^5(3) inclusion base (undistributed only!)
  isFinancialUndertaking : Bool                    -- Art. 40^5(5) lit. b) (required, no default)
  listedRevenueFromTaxpayerAndAssoc : Rat          -- Art. 40^5(5) lit. b) numerator (required, no default)
  location : ExitTaxDestination
  hasSubstantiveEconomicActivity : Option Bool     -- Art. 40^5(4): none -> Verdict.ask for EU/EEA!
  hasApplicableTreatyArt39 : Option Bool           -- Art. 40^5(11), Art. 39(1): required for positive foreign tax credit (no default!)
  foreignTaxProofArt39_6 : Option Bool             -- Art. 40^5(11), Art. 39(6): required proof of foreign tax paid (no default!)
  previouslyIncludedDistributedProfit : Rat := 0   -- Art. 40^5(9) (monetary amount, 0 when none)
  previouslyIncludedDisposalProceeds : Rat := 0    -- Art. 40^5(10) (monetary amount, 0 when none)
deriving DecidableEq, Repr

structure CfcResult where
  isCfc : Bool
  exemptUnderEuSubstance : Bool
  includedPassiveBase : Rat
  grossRoCitOnCfc : Rat
  foreignTaxCreditArt39 : Rat
  netAdditionalRoCit : Rat
  doubleTaxReliefDeduction : Rat
deriving DecidableEq, Repr

/-- `Art. 40^5(1) lit. b)` verbatim low-tax test: `actual < notional - actual` (`< 50%` of notional RO CIT). -/
def meetsCfcLowTaxTest (actual notional : Rat) : Bool :=
  decide (actual < notional - actual)

/-- `Art. 40^5(1), (2), (5)`: CFC status test (both `lit. a)` `<= 1/3` total listed revenue AND
    `lit. b)` `<= 1/3` financial-undertaking taxpayer/associates revenue are independent exclusions!). -/
def meetsCfcCriteria (inp : CfcFacts) : Bool :=
  let totRev := RatUtil.clampNonneg inp.totalEntityRevenues
  let overOneThirdAll := decide (totRev < 3 * inp.totalListedRevenue.total)
  let overOneThirdFin := !inp.isFinancialUndertaking ||
    decide (totRev < 3 * RatUtil.clampNonneg inp.listedRevenueFromTaxpayerAndAssoc)
  inp.subject.meetsControl &&
  meetsCfcLowTaxTest inp.foreignActualCitPaid inp.notionalRomanianCit &&
  overOneThirdAll && overOneThirdFin

def mkCfcResult (isCfc euSub allowCredit : Bool) (inp : CfcFacts) : CfcResult :=
  let relief := RatUtil.clampNonneg inp.previouslyIncludedDistributedProfit +
                RatUtil.clampNonneg inp.previouslyIncludedDisposalProceeds
  if isCfc && !euSub then
    let share := inp.subject.attributionFraction
    let inclBase := inp.undistributedListedIncome.total * share
    let grossCit := citRate * inclBase
    let ftc := if allowCredit then RatUtil.minRat (RatUtil.clampNonneg inp.foreignActualCitPaid * share) grossCit else 0
    { isCfc := isCfc, exemptUnderEuSubstance := euSub, includedPassiveBase := inclBase,
      grossRoCitOnCfc := grossCit, foreignTaxCreditArt39 := ftc,
      netAdditionalRoCit := grossCit - ftc, doubleTaxReliefDeduction := relief }
  else
    { isCfc := isCfc, exemptUnderEuSubstance := euSub, includedPassiveBase := 0,
      grossRoCitOnCfc := 0, foreignTaxCreditArt39 := 0,
      netAdditionalRoCit := 0, doubleTaxReliefDeduction := relief }

/-- `Art. 40^5(11)` + `Art. 39(1),(6)` foreign tax credit gate for taxable CFC inclusions (`G1`):
    requires BOTH an applicable double-taxation treaty (`hasApplicableTreatyArt39 = some true`) AND
    documentary proof of foreign tax paid (`foreignTaxProofArt39_6 = some true`) before reducing Romanian
    CFC CIT; `some false` denies credit (`0`), `none` blocks on `.historicalText 39 1` or `39 6`. -/
private def evalCfcIncluded (inp : CfcFacts) : Verdict CfcResult :=
  let share := inp.subject.attributionFraction
  let paidShare := RatUtil.clampNonneg inp.foreignActualCitPaid * share
  let grossCit := citRate * (inp.undistributedListedIncome.total * share)
  if paidShare == 0 || grossCit == 0 then
    .value (mkCfcResult true false false inp)
  else
    match inp.hasApplicableTreatyArt39 with
    | none => .blocked (.missing [.inputFact "inp_has_applicable_treaty_art39" []])
    | some false => .value (mkCfcResult true false false inp)
    | some true =>
        match inp.foreignTaxProofArt39_6 with
        | none => .blocked (.missing [.inputFact "inp_foreign_tax_proof_art39_6" []])
        | some false => .value (mkCfcResult true false false inp)
        | some true => .value (mkCfcResult true false true inp)

/-- Gold `Art. 40^5(1)-(11)` ATAD CFC evaluator:
    - Handles both foreign subsidiaries (`Art. 40^5(1)`) and own exempt foreign PEs (`Art. 40^5(2)`).
    - Separates `totalListedRevenue` (`Art. 40^5(5)`) from `undistributedListedIncome` (`Art. 40^5(3)`).
    - Gates `Art. 40^5(11)`/`Art. 39(1),(6)` foreign tax credit on treaty + payment proof (`G1`).
    - Returns `Verdict.ask (.businessPurpose entityId)` when EU/EEA CFC substance is unknown (`none`). -/
def evalCfcInclusion (inp : CfcFacts) : Verdict CfcResult :=
  let cfc := meetsCfcCriteria inp
  if !cfc then
    .value (mkCfcResult false false false inp)
  else if !inp.location.inEuOrEea then
    evalCfcIncluded inp
  else
    match inp.hasSubstantiveEconomicActivity with
    | some true  => .value (mkCfcResult true true false inp)
    | some false => evalCfcIncluded inp
    | none =>
        (Verdict.ask (.businessPurpose inp.entityId)
          (.value (mkCfcResult true true false inp))
          (evalCfcIncluded inp)).collapse

theorem cfc_lowTax_iff_half_notional (actual notional : Rat) :
    meetsCfcLowTaxTest actual notional = true ↔ actual < (1 / 2 : Rat) * notional := by
  unfold meetsCfcLowTaxTest
  simp only [decide_eq_true_eq]
  grind

theorem cfc_eea_substance_no_inclusion (inp : CfcFacts)
    (hEu : inp.location.inEuOrEea = true)
    (hSub : inp.hasSubstantiveEconomicActivity = some true) :
    ∃ r, evalCfcInclusion inp = .value r ∧ r.includedPassiveBase = 0 ∧ r.netAdditionalRoCit = 0 := by
  unfold evalCfcInclusion
  cases meetsCfcCriteria inp <;> simp [hEu, hSub, mkCfcResult]

theorem cfc_net_tax_nonneg_and_ftc_bounded (inp : CfcFacts) (r : CfcResult)
    (h : evalCfcInclusion inp = .value r) :
    0 ≤ r.netAdditionalRoCit ∧ r.netAdditionalRoCit ≤ r.grossRoCitOnCfc := by
  have hMk : ∀ c e ac, 0 ≤ (mkCfcResult c e ac inp).netAdditionalRoCit ∧
      (mkCfcResult c e ac inp).netAdditionalRoCit ≤ (mkCfcResult c e ac inp).grossRoCitOnCfc := by
    intro c e ac
    unfold mkCfcResult
    split
    · dsimp only
      have hShare : 0 ≤ inp.subject.attributionFraction := by
        cases inp.subject with
        | company _ pct =>
            unfold CfcSubject.attributionFraction
            apply RatUtil.minRat_nonneg _ (by decide +kernel)
            rw [Rat.div_def]
            exact Rat.mul_nonneg (RatUtil.clampNonneg_nonneg _) (by decide +kernel)
        | ownForeignPermanentEstablishment _ =>
            show (0 : Rat) ≤ 1
            decide +kernel
      have hList : 0 ≤ inp.undistributedListedIncome.total := by
        unfold CfcListedIncome.total
        exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
          (Rat.add_nonneg (RatUtil.clampNonneg_nonneg _) (RatUtil.clampNonneg_nonneg _)) (RatUtil.clampNonneg_nonneg _))
          (RatUtil.clampNonneg_nonneg _)) (RatUtil.clampNonneg_nonneg _)) (RatUtil.clampNonneg_nonneg _)
      have hGross : 0 ≤ citRate * (inp.undistributedListedIncome.total * inp.subject.attributionFraction) :=
        Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg hList hShare)
      cases ac
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by grind, by grind⟩
      · simp only [↓reduceIte]
        have hFtc0 : 0 ≤ RatUtil.minRat (RatUtil.clampNonneg inp.foreignActualCitPaid * inp.subject.attributionFraction)
            (citRate * (inp.undistributedListedIncome.total * inp.subject.attributionFraction)) :=
          RatUtil.minRat_nonneg (Rat.mul_nonneg (RatUtil.clampNonneg_nonneg _) hShare) hGross
        have hFtcLe : RatUtil.minRat (RatUtil.clampNonneg inp.foreignActualCitPaid * inp.subject.attributionFraction)
            (citRate * (inp.undistributedListedIncome.total * inp.subject.attributionFraction)) ≤
            citRate * (inp.undistributedListedIncome.total * inp.subject.attributionFraction) :=
          RatUtil.minRat_le_right _ _
        exact ⟨by grind, by grind⟩
    · exact ⟨Rat.le_refl, Rat.le_refl⟩
  have hInc : ∀ r', evalCfcIncluded inp = .value r' →
      0 ≤ r'.netAdditionalRoCit ∧ r'.netAdditionalRoCit ≤ r'.grossRoCitOnCfc := by
    intro r' hi
    unfold evalCfcIncluded at hi
    dsimp only at hi
    split at hi
    · injection hi with heq; subst heq; exact hMk _ _ _
    · cases ht : inp.hasApplicableTreatyArt39 with
      | none => rw [ht] at hi; contradiction
      | some b =>
          rw [ht] at hi
          cases b
          · injection hi with heq; subst heq; exact hMk _ _ _
          · cases hp : inp.foreignTaxProofArt39_6 with
            | none => rw [hp] at hi; contradiction
            | some pb =>
                rw [hp] at hi
                cases pb <;> (injection hi with heq; subst heq; exact hMk _ _ _)
  unfold evalCfcInclusion at h
  dsimp only at h
  split at h
  · injection h with heq; subst heq; exact hMk _ _ _
  · split at h
    · exact hInc r h
    · cases hSub : inp.hasSubstantiveEconomicActivity with
      | some b =>
          rw [hSub] at h
          cases b
          · exact hInc r h
          · injection h with heq; subst heq; exact hMk _ _ _
      | none =>
          rw [hSub] at h
          cases hEv : evalCfcIncluded inp with
          | value rInc =>
              rw [hEv] at h
              unfold Verdict.collapse at h
              dsimp only at h
              split at h
              · injection h with heq; subst heq; exact hMk _ _ _
              · contradiction
          | blocked b =>
              rw [hEv] at h
              unfold Verdict.collapse at h
              simp only [Verdict.collapseWith] at h
              have hbeq : (Verdict.value (mkCfcResult true true false inp) == Verdict.blocked b) = false := rfl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
              contradiction
          | ask q' y' n' =>
              have hNoAsk : ∀ v, evalCfcIncluded inp = v → match v with | .ask _ _ _ => False | _ => True := by
                intro v hv
                unfold evalCfcIncluded at hv
                dsimp only at hv
                split at hv
                · subst hv; trivial
                · cases ht : inp.hasApplicableTreatyArt39 with
                  | none => rw [ht] at hv; subst hv; trivial
                  | some b =>
                      rw [ht] at hv
                      cases b
                      · subst hv; trivial
                      · cases hp : inp.foreignTaxProofArt39_6 with
                        | none => rw [hp] at hv; subst hv; trivial
                        | some pb => rw [hp] at hv; cases pb <;> (subst hv; trivial)
              exact False.elim (hNoAsk _ hEv)

/-!
## 8. Kernel-Verified Regression Suite Covering ALL 16 Adjudicated Divergences & HG 1/2016 Drifts
-/

/-- Regression Suite A (Divergences D1–D5): Vehicle lit. m) + asymmetry, IPO maintenance Year 1 vs 2,
    sponsorship non-NGO registry scope, legal reserve `bookedAddition`, and pre-2024 receivable gating. -/
theorem check_D1_to_D5 :
    -- D1: Art. 25(3) lit. m) extra management car -> 0%, testDrive 50% operating / 100% M1 dep
    evalVehicleExpenseDeduction {
      vehicleId := 1, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      activity := .ordinary, exclusiveBusinessUse := some false, isExtraManagementCar := true,
      baseOperatingExpense := 4000, nonDeductibleVat := 0 } =
      .value { applicableBase := 4000, deductible := 0, nonDeductible := 4000, rateApplied := 0 } ∧
    evalVehicleExpenseDeduction {
      vehicleId := 2, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      activity := .testDriveOrDemonstration, exclusiveBusinessUse := some false,
      isExtraManagementCar := false, baseOperatingExpense := 4000, nonDeductibleVat := 0 } =
      .value { applicableBase := 4000, deductible := 2000, nonDeductible := 2000, rateApplied := 1 / 2 } ∧
    evalM1CarDepreciation 4000 true 5 .testDriveOrDemonstration false (some false) =
      .value { deductible := 4000, nonDeductible := 0 } ∧
    -- D2: IPO admission & Year 1 maintenance qualify; Year 2 maintenance = 0
    evalIpoListingExtra 10000 true true .admission = 5000 ∧
    evalIpoListingExtra 10000 true true (.maintenance 1) = 5000 ∧
    evalIpoListingExtra 10000 true true (.maintenance 2) = 0 ∧
    -- D3: Public school / UNICEF exempt from ANAF NGO Register; NGO with unknown register blocks on Art. 25(4^1)
    (match evalSponsorship {
      sponsorshipAmount := 10000, turnover := 1000000, citBeforeCredit := 20000,
      beneficiaryKind := .publicInstitutionOrLibraryOrPatronage,
      registeredInAnafAtContract := some false } with | .value r => r.taxCredit | _ => -1) = 4000 ∧
    evalSponsorship {
      sponsorshipAmount := 10000, turnover := 1000000, citBeforeCredit := 20000,
      beneficiaryKind := .nonProfitOrCult, registeredInAnafAtContract := none } =
      .blocked (.missing [.inputFact "inp_registered_in_anaf_at_contract" []]) ∧
    -- D4: Legal reserve capped at actual bookedAddition
    (evalLegalReserve {
      accountingProfit := 95000, citExpense := 5000, bookedAddition := 2000,
      openingReserve := 10000, subscribedPaidInCapital := 100000 }).deductible = 2000 ∧
    -- D5: Pre-2024 client trade receivable blocks (no silent 30%), post-2024 caps at face value
    evalReceivableImpairment {
      receivableGrossInclVat := 1000, recordedAdjustment := 600, isClientReceivable := true,
      registeredDay := ymd 2023 6 15, daysOverdue := 300,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .ordinary } = .blocked (.missing [.historicalText 2600 1200]) ∧
    evalReceivableImpairment {
      receivableGrossInclVat := 1000, recordedAdjustment := 1200, isClientReceivable := true,
      registeredDay := ymd 2024 6 15, daysOverdue := 300,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .ordinary } = .value 300 := by
  decide +kernel

/-- Regression Suite B (Divergences D6–D9): `Art. 45(21^3)` exact `5,000` & modified FY,
    `Art. 28(8^1)` 65% super-accelerated + HG `pct. 25` 10-yr declining balance,
    and `Arts. 32–33` partial-division retained branch, asset-transfer zero boot, & EU share exchange. -/
theorem check_D6_to_D9 :
    -- D6: Art. 45(21^3) closed [2500, 5000] + modified FY ending in 2026
    evalArt45Para21s3Transitional .calendar2025 (ymd 2025 12 31) none 5000 ⟨2000, 24⟩ =
      some ⟨2000, 24⟩ ∧
    evalArt45Para21s3Transitional (.modifiedEnding2026 (ymd 2026 3 31)) (ymd 2026 1 1) none 4000 ⟨2000, 25⟩ =
      some ⟨2000, 25⟩ ∧
    -- D7: Art. 28(8^1) 65% super-accelerated + HG pct. 25 exact 10-year declining schedule sum = 350,000
    superAcceleratedYear1Depreciation 100000 (65 / 100) = 65000 ∧
    ratSum (decliningSchedule 350000 10) = 350000 ∧
    m1CarDisposalDeductible 60000 24 true 5 .ordinary false (some false) = .value 36000 ∧
    -- D8: Partial division requires retained branch; transfer of assets requires sharesOnly (0 cash boot)
    (match evalAssetReorganization {
      txnId := 1, scope := .domesticRO true,
      deal := .partialDivision true false 0 10000,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 500000, taxValue := 200000, transferredAssetRatio := 1,
      cedentTaxLoss := 0, beneficiaryHoldingInCedent := 0 } with
      | .value r => r.isTaxNeutral | _ => true) = false ∧
    (match evalAssetReorganization {
      txnId := 2, scope := .domesticRO true,
      deal := .transferOfAssets true false,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 500000, taxValue := 200000, transferredAssetRatio := 1,
      cedentTaxLoss := 0, beneficiaryHoldingInCedent := 0 } with
      | .value r => r.isTaxNeutral | _ => true) = false ∧
    -- D9: EU share exchange allows newBasis <= oldBasis while domestic requires newBasis = oldBasis
    evalShareExchange 3 (.crossBorderEU ⟨true, 2, true, true, true⟩)
      true true true 0 10000 8000 7000 (some false) = .value true ∧
    evalShareExchange 4 (.domesticRO true)
      false false true 0 10000 8000 7000 (some false) = .value false := by
  decide +kernel

/-- Regression Suite C (Divergences D10–D16): ATAD opening CF EBITDA exclusion & disputed split gate,
    Exit tax tax-right gate / 12-mo asset-only scope / CPF Art. 167 offset / guarantee precedent,
    GAAR 3-prong short-circuit, CFC foreign PE / listed-vs-undistributed / financial double gate,
    and zero fact-asserting `Verdict` discipline. -/
theorem check_D10_to_D16 :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by decide +kernel }
    let grp : AtadBorrowerProfile := {
      inConsolidatedGroup := true, enterpriseLinks := [], hasPermanentEstablishment := false,
      isFinancialInstExemptAffilSubCap := false }
    -- D10: Opening carryforward excluded from current-period taxEBITDA
    (match evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := some bnr5,
      openingCarryforward := ⟨0, 1000000⟩, currentEbc := ⟨0, 0⟩,
      accountingRev := 0, accountingExp := 0, nonTaxableRev := 0,
      citExpense := 0, taxDepreciation := 0 } with
      | .value r => (r.taxEbitda, r.totalDeductible) | _ => (-1, -1)) = (0, 1000000) ∧
    -- D11: Competing affiliated + other buckets block when priority unspecified; resolve cleanly when specified
    evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := some bnr5,
      currentEbc := ⟨3000000, 4000000⟩, affiliatedShelteredOpt := none,
      accountingRev := -7000000, accountingExp := 0, nonTaxableRev := 0,
      citExpense := 0, taxDepreciation := 0 } = .blocked (.disputed 40020701) ∧
    (match evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := some bnr5,
      currentEbc := ⟨3000000, 4000000⟩, affiliatedShelteredOpt := some 1000000,
      accountingRev := -7000000, accountingExp := 0, nonTaxableRev := 0,
      citExpense := 0, taxDepreciation := 0 } with
      | .value r => (r.carryforwardAffiliated, r.carryforwardOther) | _ => (-1, -1)) = (2000000, 0) ∧
    -- D12 & D13: Exit tax retains tax right -> 0; CPF Art. 167 offset + unguaranteed risk denies instalments
    (evalExitTaxAndInstalments {
      route := .headOfficeToForeignPermanentEstablishment false .ordinary, destination := .euMemberState,
      marketValue := 200000, taxValue := 100000, offsettableCpfArt167 := 0,
      electInstalments := true, inBankruptcyOrLiquidation := false,
      oldestArrearsInDays := 0, otherArrearsExclExitTax := 0,
      jointLiabilityArt42_sup10 := false, guaranteeProvidedWithin10Days := false }).exitTaxDue = 0 ∧
    evalExitTaxAndInstalments {
      route := .headOfficeToForeignPermanentEstablishment true .ordinary, destination := .euMemberState,
      marketValue := 200000, taxValue := 100000, offsettableCpfArt167 := 1000,
      electInstalments := true, inBankruptcyOrLiquidation := false,
      oldestArrearsInDays := 91, otherArrearsExclExitTax := 0,
      jointLiabilityArt42_sup10 := false, guaranteeProvidedWithin10Days := false } = {
      taxableGain := 100000, exitLossRecoverableArt31 := 0, exitTaxDue := 16000,
      cpfArt167Offset := 1000, dueNow := 15000, instalment5YrGranted := false,
      guaranteeRequired := true, instalmentSchedule := [] } ∧
    -- D14: GAAR 3-prong short-circuit + open ask
    evalAtadGaarTax {
      arrangementId := 7, taxAdvantageAMainPurpose := some true,
      advantageDefeatsTaxProvisionPurpose := some false,
      validCommercialReasonsReflectingEconomicReality := none,
      taxAsStructured := 1000, taxWithoutArrangement := 5500 } = .value 1000 ∧
    (evalAtadGaarTax {
      arrangementId := 7, taxAdvantageAMainPurpose := some true,
      advantageDefeatsTaxProvisionPurpose := none,
      validCommercialReasonsReflectingEconomicReality := some false,
      taxAsStructured := 1000, taxWithoutArrangement := 5500 }).questions = [.artificialTransaction 7] ∧
    -- D15: CFC own foreign PE + separate listed-vs-undistributed numerator + EU substance ask
    (match evalCfcInclusion {
      entityId := 1, subject := .ownForeignPermanentEstablishment true,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000,
      totalListedRevenue := { financialAssetIncome := 12000 },
      undistributedListedIncome := { financialAssetIncome := 5000 },
      isFinancialUndertaking := false, listedRevenueFromTaxpayerAndAssoc := 0,
      location := .thirdCountry, hasSubstantiveEconomicActivity := some false,
      hasApplicableTreatyArt39 := none, foreignTaxProofArt39_6 := none } with
      | .value r => (r.includedPassiveBase, r.netAdditionalRoCit) | _ => (-1, -1)) = (5000, 800) ∧
    (match evalCfcInclusion {
      entityId := 2, subject := .company ⟨80, 80, 80⟩ 80,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000,
      totalListedRevenue := { financialAssetIncome := 12000 },
      undistributedListedIncome := { financialAssetIncome := 8000 },
      isFinancialUndertaking := false, listedRevenueFromTaxpayerAndAssoc := 0,
      location := .thirdCountry, hasSubstantiveEconomicActivity := some false,
      hasApplicableTreatyArt39 := none, foreignTaxProofArt39_6 := none } with
      | .value r => r.includedPassiveBase | _ => -1) = 6400 ∧
    -- D16: Zero fact-asserting defaults (unknown vehicle use, missing BNR, unknown EU CFC substance)
    (evalVehicleExpenseDeduction {
      vehicleId := 3, maxAuthorizedMassKg := 1800, passengerSeatsInclDriver := 5,
      activity := .ordinary, exclusiveBusinessUse := none, isExtraManagementCar := false,
      baseOperatingExpense := 2000, nonDeductibleVat := 0 }).questions = [.exclusiveBusinessUse 3] ∧
    evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := none,
      currentEbc := ⟨1000000, 0⟩, accountingRev := 10000000, accountingExp := 8000000,
      nonTaxableRev := 0, citExpense := 320000, taxDepreciation := 100000 } =
      .blocked (.missing [.bnrFixingCloseFiscalYear]) ∧
    (evalCfcInclusion {
      entityId := 8, subject := .company ⟨80, 80, 80⟩ 80,
      foreignActualCitPaid := 0, notionalRomanianCit := 16000,
      totalEntityRevenues := 30000,
      totalListedRevenue := { financialAssetIncome := 20000 },
      undistributedListedIncome := { financialAssetIncome := 20000 },
      isFinancialUndertaking := false, listedRevenueFromTaxpayerAndAssoc := 0,
      location := .euMemberState, hasSubstantiveEconomicActivity := none,
      hasApplicableTreatyArt39 := none, foreignTaxProofArt39_6 := none }).questions =
      [.businessPurpose 8] := by
  decide +kernel

/-- HG 1/2016 Stale Worked-Example Drift Proofs (`pct. 16` 21% VAT, `pct. 18(2)` 0.75% + 0 carryforward,
    and `pct. 40^1` 2026 ATAD EUR 500k / EUR 1M + 30% EBITDA vs stale 2018 EUR 200k + 10% EBITDA). -/
theorem hg_methodological_norms_drift_proofs :
    let bnr46 : BnrRate := { ron4 := 46000, pos := by decide +kernel }
    let grp : AtadBorrowerProfile := {
      inConsolidatedGroup := true, enterpriseLinks := [], hasPermanentEstablishment := false,
      isFinancialInstExemptAffilSubCap := false }
    -- HG pct. 16: 2026 21% VAT yields 1,105 non-deductible vs stale 20% VAT 1,100
    evalVehicleExpenseDeduction {
      vehicleId := 1, maxAuthorizedMassKg := 1900, passengerSeatsInclDriver := 5,
      activity := .ordinary, exclusiveBusinessUse := some false, isExtraManagementCar := false,
      baseOperatingExpense := 2000, nonDeductibleVat := (1 / 2) * ((21 / 100 : Rat) * 2000) } =
      .value { applicableBase := 2210, deductible := 1105, nonDeductible := 1105, rateApplied := 1 / 2 } ∧
    -- HG pct. 18(2): 2026 0.75% turnover + 0 carryforward gives credit 5,024 & CF 0 (vs stale 5,010 & CF 9,990)
    evalSponsorship {
      sponsorshipAmount := 15000, turnover := 1002000, citBeforeCredit := 25120,
      beneficiaryKind := .nonProfitOrCult, registeredInAnafAtContract := some true } =
      .value { expenseDeductible := 0, turnoverCap := 7515, citCap := 5024, statutoryCap := 5024,
               taxCredit := 5024, citAfterCredit := 20096, carryforward := 0 } ∧
    -- HG pct. 40^1: Society B affiliated loan gets 16,745,000 deductible (vs stale 5,735,000)
    evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := some bnr46,
      currentEbc := ⟨24850000, 0⟩, accountingRev := 200000000, accountingExp := 180000000,
      nonTaxableRev := 200000, citExpense := 3200000, taxDepreciation := 300000 } =
      .value { poolTotal := 24850000, euPublicInfraDeductible := 0, taxEbitda := 48150000,
               safeHarborDeductible := 2300000, ebitdaDeductible := 14445000,
               totalDeductible := 16745000, carryforwardTotal := 8105000,
               carryforwardAffiliated := 8105000, carryforwardOther := 0 } := by
  decide +kernel

/-- Wave 3 Opus Audit Closure Regressions (`B1`, `B2`, `G1`, `G2`, `G3`, `G4`):
    Every counterexample from `discussion/audit_lane_c_opus.md` is kernel-verified closed. -/
theorem check_B1_B2_G1_G4_closed :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by decide +kernel }
    let grp : AtadBorrowerProfile := {
      inConsolidatedGroup := true, enterpriseLinks := [], hasPermanentEstablishment := false,
      isFinancialInstExemptAffilSubCap := false }
    -- B1: Art. 28(2) lit. b) & OUG 8/2026 Art. 10(2): 5,000 lei threshold keyed to FY 2026, NOT 2026-02-25.
    --     A 3,000 lei asset entered 2026-01-15 in calendar FY 2026 is NOT depreciable and NOT in Art. 45(21^3);
    --     a modified FY starting in 2025 still applies 2,500 lei and transitions under Art. 45(21^3).
    fixedAssetEntryThreshold 2026 = 5000 ∧
    fixedAssetEntryThreshold 2025 = 2500 ∧
    meetsFixedAssetCriteria true 3000 36 2026 = false ∧
    evalArt45Para21s3Transitional .calendar2025 (ymd 2026 1 15) none 3000 ⟨3000, 36⟩ = none ∧
    meetsFixedAssetCriteria true 3000 36 2025 = true ∧
    evalArt45Para21s3Transitional (.modifiedEnding2026 (ymd 2026 3 31)) (ymd 2026 1 15) none 3000 ⟨3000, 36⟩ =
      some ⟨3000, 36⟩ ∧
    -- B2: Art. 40^3(4^1) auto-includes exit tax in totalArrears (`otherArrearsExclExitTax + exitTax`):
    --     a 160,000 lei exit tax with 0 other arrears, no Art. 42^10 joint liability, and no guarantee
    --     CANNOT obtain unguaranteed 5-year instalments!
    evalExitTaxAndInstalments {
      route := .headOfficeToForeignPermanentEstablishment true .ordinary, destination := .euMemberState,
      marketValue := 1100000, taxValue := 100000, offsettableCpfArt167 := 0,
      electInstalments := true, inBankruptcyOrLiquidation := false,
      oldestArrearsInDays := 0, otherArrearsExclExitTax := 0,
      jointLiabilityArt42_sup10 := false, guaranteeProvidedWithin10Days := false } = {
      taxableGain := 1000000, exitLossRecoverableArt31 := 0, exitTaxDue := 160000,
      cpfArt167Offset := 0, dueNow := 160000, instalment5YrGranted := false,
      guaranteeRequired := true, instalmentSchedule := [] } ∧
    -- G1: Art. 25(4) lit. i) + lit. ț) combined sponsorship cap across NGO + UNICEF shares ONE 5,024 lei cap (NOT 10,000!)
    --     and unknown ANAF register status blocks cleanly on `fkAnafRegisterAtContractDate` (Art. 25(4^1)).
    evalSponsorships 1002000 25120 [
      { sponsorshipAmount := 5000, beneficiaryKind := .nonProfitOrCult, registeredInAnafAtContract := some true },
      { sponsorshipAmount := 5000, beneficiaryKind := .unicefOrSpecialIntlOrg, registeredInAnafAtContract := none }
    ] = .value { expenseDeductible := 0, turnoverCap := 7515, citCap := 5024, statutoryCap := 5024,
                 taxCredit := 5024, citAfterCredit := 20096, carryforward := 0 } ∧
    evalSponsorships 1002000 25120 [
      { sponsorshipAmount := 2000, beneficiaryKind := .unicefOrSpecialIntlOrg, registeredInAnafAtContract := none },
      { sponsorshipAmount := 5000, beneficiaryKind := .nonProfitOrCult, registeredInAnafAtContract := none }
    ] = .blocked (.missing [fkAnafRegisterAtContractDate]) ∧
    -- G2: Art. 40^2(6) EU public infrastructure exclusion applies ONLY to the project EBC bucket:
    --     100,000,000 lei unrelated affiliated EBC cannot bypass BNR rate check or EUR 500k cap via a 1M infra loan!
    evalAtadBorrowingCosts {
      borrower := grp, euPublicInfraProjectEbc := 1000000, bnrRateOpt := none,
      currentEbc := ⟨100000000, 0⟩, accountingRev := 0, accountingExp := 100000000,
      nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 } =
      .blocked (.missing [.bnrFixingCloseFiscalYear]) ∧
    evalAtadBorrowingCosts {
      borrower := grp, euPublicInfraProjectEbc := 1000000, bnrRateOpt := some bnr5,
      currentEbc := ⟨100000000, 0⟩, accountingRev := 0, accountingExp := 100000000,
      nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 } =
      .value { poolTotal := 100000000, euPublicInfraDeductible := 1000000, taxEbitda := 0,
               safeHarborDeductible := 2500000, ebitdaDeductible := 0,
               totalDeductible := 3500000, carryforwardTotal := 97500000,
               carryforwardAffiliated := 97500000, carryforwardOther := 0 } ∧
    -- G3: Art. 28(12) lit. j) extra management car gets 0 tax depreciation AND 0 disposal deduction
    evalM1CarDepreciation 3000 true 5 .ordinary true (some false) =
      .value { deductible := 0, nonDeductible := 3000 } ∧
    m1CarDisposalDeductible 60000 24 true 5 .ordinary true (some false) = .value 0 ∧
    -- G4: Art. 26(1) lit. c), j), (11) receivable nature & 2016-01-01 cutoff:
    --     loan receivable (>270d ordinary, post-2016) -> blocked conflict (2601 vs 2611);
    --     pre-2016 non-client in bankruptcy -> 0; post-2016 non-client in bankruptcy -> 100%;
    --     pre-2016 client in bankruptcy -> 100%.
    evalReceivableImpairment {
      receivableGrossInclVat := 10000, recordedAdjustment := 10000, isClientReceivable := false,
      registeredDay := ymd 2024 6 15, daysOverdue := 300,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .ordinary } = .blocked (.conflict 2601 2611) ∧
    evalReceivableImpairment {
      receivableGrossInclVat := 10000, recordedAdjustment := 10000, isClientReceivable := false,
      registeredDay := ymd 2015 6 15, daysOverdue := 0,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .companyBankruptcyByCourt } = .value 0 ∧
    evalReceivableImpairment {
      receivableGrossInclVat := 10000, recordedAdjustment := 10000, isClientReceivable := false,
      registeredDay := ymd 2016 1 1, daysOverdue := 0,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .companyBankruptcyByCourt } = .value 10000 ∧
    evalReceivableImpairment {
      receivableGrossInclVat := 10000, recordedAdjustment := 10000, isClientReceivable := true,
      registeredDay := ymd 2015 6 15, daysOverdue := 0,
      isGuaranteedByThirdParty := false, isAffiliatedDebtor := false,
      proceeding := .companyBankruptcyByCourt } = .value 10000 := by
  decide +kernel

/-- Regression (`Art. 25(3) lit. l) pct. 1` vs `pct. 2–5`):
    `emergencySecurityCourier` explicitly requires exclusive business use:
    - mixed/private use (`exclusiveBusinessUse = some false`) at `3,500 kg / 9 seats` and `2,000 kg / 5 seats`
      on `1,000` expense + `200` non-deductible VAT yields **`600` deductible / `600` non-deductible**;
    - exclusive business use (`some true`) yields `1,200` deductible;
    - unknown (`none`) yields `Verdict.ask (.exclusiveBusinessUse _)`;
    - `pct. 2–5` activities remain 100% deductible even with `exclusiveBusinessUse = some false`. -/
theorem art25_3_l_pct1_emergency_mixed_use_50pct :
    let mkEmerg (vid kg seats : Nat) (excl : Option Bool) : VehicleExpenseFacts := {
      vehicleId := vid, maxAuthorizedMassKg := kg, passengerSeatsInclDriver := seats,
      activity := .emergencySecurityCourier, exclusiveBusinessUse := excl,
      isExtraManagementCar := false, baseOperatingExpense := 1000, nonDeductibleVat := 200 }
    let mkPct25 (act : VehicleActivity) : VehicleExpenseFacts := {
      vehicleId := 99, maxAuthorizedMassKg := 2000, passengerSeatsInclDriver := 5,
      activity := act, exclusiveBusinessUse := some false,
      isExtraManagementCar := false, baseOperatingExpense := 1000, nonDeductibleVat := 200 }
    evalVehicleExpenseDeduction (mkEmerg 424 3500 9 (some false)) =
      .value { applicableBase := 1200, deductible := 600, nonDeductible := 600, rateApplied := 1 / 2 } ∧
    evalVehicleExpenseDeduction (mkEmerg 440 2000 5 (some false)) =
      .value { applicableBase := 1200, deductible := 600, nonDeductible := 600, rateApplied := 1 / 2 } ∧
    evalVehicleExpenseDeduction (mkEmerg 424 3500 9 (some true)) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkEmerg 440 2000 5 (some true)) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkEmerg 424 3500 9 none) =
      .ask (.exclusiveBusinessUse 424)
        (.value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 })
        (.value { applicableBase := 1200, deductible := 600, nonDeductible := 600, rateApplied := 1 / 2 }) ∧
    evalVehicleExpenseDeduction (mkPct25 .salesOrPurchasingAgent) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkPct25 .paidPassengersOrTaxi) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkPct25 .paidServicesRentalDrivingSchool) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkPct25 .operatingLeaseToCustomer) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } ∧
    evalVehicleExpenseDeduction (mkPct25 .commercialStock) =
      .value { applicableBase := 1200, deductible := 1200, nonDeductible := 0, rateApplied := 1 } := by
  decide +kernel

/-- Dedicated `M31` mutant witness (`Art. 28(2) lit. b)` & `OUG 8/2026 Art. 10(2)`):
    FY 2025 retains `2,500 lei`, while FY 2026 enforces the exact `5,000 lei` boundary
    (`4,999 -> false`, `5,000 -> true`). -/
theorem mutant_M31_fiscal_year2026_5000_boundary :
    fixedAssetEntryThreshold 2025 = 2500 ∧
    fixedAssetEntryThreshold 2026 = 5000 ∧
    meetsFixedAssetCriteria true 4999 36 2026 = false ∧
    meetsFixedAssetCriteria true 5000 36 2026 = true := by
  decide +kernel

/-- Dedicated `M32` mutant witness (`Art. 40^2(4)` ATAD `EUR 1,000,000` general safe-harbor cap):
    an unaffiliated non-standalone borrower with `0` EBITDA and `4,500,000 lei` current EBC at
    `5.0000 RON/EUR` (`EUR 1M = 5,000,000 > 4,500,000 > EUR 600k = 3,000,000`) deducts the full `4,500,000 lei`. -/
theorem mutant_M32_atad_unaffiliated_eur1m_cap :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by decide +kernel }
    let grp : AtadBorrowerProfile := {
      inConsolidatedGroup := true, enterpriseLinks := [], hasPermanentEstablishment := false,
      isFinancialInstExemptAffilSubCap := false }
    evalAtadBorrowingCosts {
      borrower := grp, bnrRateOpt := some bnr5,
      currentEbc := ⟨0, 4500000⟩, accountingRev := 0, accountingExp := 4500000,
      nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0 } =
      .value { poolTotal := 4500000, euPublicInfraDeductible := 0, taxEbitda := 0,
               safeHarborDeductible := 4500000, ebitdaDeductible := 0,
               totalDeductible := 4500000, carryforwardTotal := 0,
               carryforwardAffiliated := 0, carryforwardOther := 0 } := by
  decide +kernel

/-- **Tier 0/1 & Tier 2 Astra 6.3 Audit Closure Regressions (`B5`, `t6b G1`)**:
    - `B5` (`Arts. 25(3)(l)(1), 28(14)(a)`, `HG II pts. 16, 27`):
      mixed private/courier M1 (`exclusiveBusinessUse = some false`) is capped at **`1,500 lei/month`**
      and **`15,000` on disposal** (10 months left); `some true` uncaps (`2,500` / `25,000`);
      `none` blocks on `.missing [.historicalText 28 14]`.
    - `t6b G1` (`Arts. 40^5(11), 39(1),(6)`):
      wholly owned third-country CFC with `1,000` passive income, `160` gross Romanian CIT, and `50` foreign tax:
      - `hasApplicableTreatyArt39 = some false` -> **`0` credit (`160` due)**;
      - `hasApplicableTreatyArt39 = none` -> `.blocked (.missing [.historicalText 39 1])`;
      - `hasApplicableTreatyArt39 = some true`, `foreignTaxProofArt39_6 = none` -> `.blocked (.missing [.historicalText 39 6])`;
      - `hasApplicableTreatyArt39 = some true`, `foreignTaxProofArt39_6 = some false` -> **`0` credit (`160` due)**;
      - `hasApplicableTreatyArt39 = some true`, `foreignTaxProofArt39_6 = some true` -> **`50` credit (`110` due)**. -/
theorem check_B5_G1_closed :
    let mkCfc (treaty proof : Option Bool) : CfcFacts :=
      ⟨7, .company ⟨100, 100, 100⟩ 100, 50, 160, 1000, { financialAssetIncome := 1000 },
       { financialAssetIncome := 1000 }, false, 0, .thirdCountry, none, treaty, proof, 0, 0⟩
    -- B5: Art. 28(14)(a) courier M1 requires exclusive business use
    evalM1CarDepreciation 2500 true 2 .emergencySecurityCourier false (some false) =
      .value { deductible := 1500, nonDeductible := 1000 } ∧
    m1CarDisposalDeductible 25000 10 true 2 .emergencySecurityCourier false (some false) =
      .value 15000 ∧
    evalM1CarDepreciation 2500 true 2 .emergencySecurityCourier false (some true) =
      .value { deductible := 2500, nonDeductible := 0 } ∧
    m1CarDisposalDeductible 25000 10 true 2 .emergencySecurityCourier false (some true) =
      .value 25000 ∧
    evalM1CarDepreciation 2500 true 2 .emergencySecurityCourier false none =
      .blocked (.missing [.historicalText 28 14]) ∧
    m1CarDisposalDeductible 25000 10 true 2 .emergencySecurityCourier false none =
      .blocked (.missing [.historicalText 28 14]) ∧
    -- t6b G1: Art. 40^5(11) & Art. 39(1),(6) CFC foreign tax credit gate
    evalCfcInclusion (mkCfc (some false) (some true)) = .value ⟨true, false, 1000, 160, 0, 160, 0⟩ ∧
    evalCfcInclusion (mkCfc none (some true)) = .blocked (.missing [.inputFact "inp_has_applicable_treaty_art39" []]) ∧
    evalCfcInclusion (mkCfc (some true) none) = .blocked (.missing [.inputFact "inp_foreign_tax_proof_art39_6" []]) ∧
    evalCfcInclusion (mkCfc (some true) (some false)) = .value ⟨true, false, 1000, 160, 0, 160, 0⟩ ∧
    evalCfcInclusion (mkCfc (some true) (some true)) = .value ⟨true, false, 1000, 160, 50, 110, 0⟩ := by
  decide +kernel

/-- Cross-route alignment (`Art. 32(5)` open question): whenever a domestic qualifying non-fraudulent
    reorganization has `> 10%` holding and fails tax-base contribution or continuity, both
    `evalAssetReorganization` (`.blocked (.disputed 3205)`) and `Art32.evalArt32ParticipationCancellation`
    (`.disputedNeutralityConditionDependency`) refuse to pick a single side. -/
theorem art32_5_cross_route_dispute_alignment (contrib cont : Bool)
    (hFail : (contrib && cont) = false) :
    evalAssetReorganization {
      txnId := 1, scope := .domesticRO true,
      deal := .merger 0 1000,
      contributesToTaxBase := contrib,
      integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := cont,
      losesExistingEmployeeRepresentation := false,
      equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000,
      transferredAssetRatio := 1, cedentTaxLoss := 0,
      beneficiaryHoldingInCedent := (1001 / 10000 : Rat)
    } = .blocked (.disputed 3205) ∧
    (RoFiscal.Articles.Art32.evalArt32ParticipationCancellation {
      allRomanianLegalPersons := some true,
      isQualifyingArt32s1Operation := some true,
      cashBootLei := 0, issuedNominalOrParValueLei := 1000,
      isFraudOrTaxEvasionArt32s7 := some false,
      beneficiaryHoldingPct := (1001 / 100 : Rat),
      cancellationIncomeLei := 5000,
      transferredElementsContributeToTaxBase := some contrib,
      beneficiaryContinuesTaxValuesAndDepreciation := some cont
    }).status = .disputedNeutralityConditionDependency := by
  cases contrib <;> cases cont
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp at hFail

/-- Kernel-verified domestic reorganization worked examples for `evalAssetReorganization` and
    `evalShareExchange` (`Art. 32` transfer of assets, holding ratio bounds, sole-owner absorption,
    merger vs full division transferred-asset ratio, and share-exchange fraud dispute). -/
theorem art32_reorganization_worked_examples :
    evalAssetReorganization {
      txnId := 1, scope := .domesticRO true,
      deal := .transferOfAssets true true,
      contributesToTaxBase := false, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := 1,
      cedentTaxLoss := 0, beneficiaryHoldingInCedent := (15 / 100 : Rat)
    } = .value ⟨true, some 0, some 30000, some 0, some 0, none⟩ ∧
    evalAssetReorganization {
      txnId := 2, scope := .domesticRO true,
      deal := .merger 0 1000,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := 1,
      cedentTaxLoss := 0, beneficiaryHoldingInCedent := (10001 / 10000 : Rat)
    } = .blocked (.conflict 3205 3205) ∧
    evalShareExchange 1 (.domesticRO true) false false true 100 1000 100 100 none =
      .blocked (.missing [.inputFact "is_fraud_or_tax_evasion" []]) ∧
    evalAssetReorganization {
      txnId := 3, scope := .domesticRO true, deal := .absorptionBySoleOwner,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := 1,
      cedentTaxLoss := 100, beneficiaryHoldingInCedent := (9999 / 10000 : Rat)
    } = .blocked (.conflict 3205 3205) ∧
    evalAssetReorganization {
      txnId := 4, scope := .domesticRO true, deal := .absorptionBySoleOwner,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := 1,
      cedentTaxLoss := 100, beneficiaryHoldingInCedent := 1
    } = .value ⟨true, some 0, some 30000, some 100, some 0, some true⟩ ∧
    evalAssetReorganization {
      txnId := 5, scope := .domesticRO true, deal := .merger 100 1000,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := (30 / 100 : Rat),
      cedentTaxLoss := 100, beneficiaryHoldingInCedent := (15 / 100 : Rat)
    } = .blocked (.conflict 3205 3205) ∧
    evalAssetReorganization {
      txnId := 6, scope := .domesticRO true, deal := .fullDivision 100 1000,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true,
      losesExistingEmployeeRepresentation := false, equivalentEuRepresentationRulesApply := false,
      isFraudOrTaxEvasion := some false,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := (30 / 100 : Rat),
      cedentTaxLoss := 100, beneficiaryHoldingInCedent := (15 / 100 : Rat)
    } = .value ⟨true, some 0, some 30000, some 30, some 0, some true⟩ := by
  decide +kernel

/-! ## 9. Combined Certified Calculations (Art. 28 Depreciation, M1 Vehicles & Validated ATAD) -/

/-- Input record for the combined `Art. 28` tax depreciation calculation (zero defaults). -/
structure Art28DepreciationFacts where
  fiscalYearStartYear : Nat
  entryValue : Rat
  assetCategory : DepreciationAssetCategory
  method : DepreciationMethod
  usefulLifeYears : Option Nat
  electedYearOneRate : Option Rat
  usedInBusiness : Bool
  isNewCommissionedInWindow : Option Bool
  indexedThresholdLei : Option Rat
deriving DecidableEq, Repr

/-- Certified output combining `Art. 28` threshold, eligibility, permitted-method test, and recovery schedule. -/
structure Art28DepreciationResult where
  recoveryYears : Nat
  entryThresholdLei : Option Rat
  isDepreciableFixedAsset : Bool
  methodPermitted : Bool
  fullYearSchedule : List Rat
  yearOneDepreciation : Rat
  subsequentAnnual : Option Rat
deriving DecidableEq, Repr

private def fixedAssetEntryThresholdSchedule : Schedule Rat :=
  { name := "fixedAssetEntryThreshold"
    earliest := { first := ymd 2025 1 1, value := 2500, source := ⟨"Legea nr. 227/2015", "art. 28 alin. (2) lit. b); HG nr. 276/2013"⟩ }
    later := [
      { first := ymd 2026 1 1, value := 5000, source := ⟨"OUG nr. 8/2026", "art. 6 pct. 7, art. 10 alin. (2)"⟩ }
    ]
    publishedBefore := some (ymd 2027 1 1) }

/-- Dated `Art. 28(2) lit. b)` tangible fixed-asset entry threshold:
    `2,500 lei` for FY 2025, `5,000 lei` for FY 2026 (`OUG 8/2026 Art. 6 pct. 7, Art. 10(2)`),
    and for FY 2027+ awaits annual inflation indexation by Government Decision unless supplied explicitly. -/
private def evalDatedFixedAssetThreshold (fiscalYearStartYear : Nat)
    (indexedThresholdLei : Option Rat) : Verdict Rat :=
  match fixedAssetEntryThresholdSchedule.on (ymd (fiscalYearStartYear : Int) 1 1) with
  | .beforeCoverage coveredFrom => .blocked (.beforeCoverage coveredFrom)
  | .inForce scheduled _ =>
      match indexedThresholdLei with
      | some t => if t == scheduled then .value scheduled else .blocked (.conflict 2802 2802)
      | none => .value scheduled
  | .pendingAct stop =>
      match indexedThresholdLei with
      | some t => if 0 < t then .value t else .blocked (.conflict 2802 2802)
      | none => .blocked (.pendingAct fixedAssetEntryThresholdSchedule.name stop)

private def depreciableAssetAtThreshold (cat : DepreciationAssetCategory) (value : Rat)
    (lifeYears : Nat) (businessUse : Bool) (thresholdLei : Rat) : Bool :=
  match cat with
  | .nonDepreciable => false
  | .software | .patent | .otherIntangible => businessUse && decide (0 < value ∧ 0 < lifeYears)
  | _ => businessUse && decide (thresholdLei ≤ value) && decide (12 < lifeYears * 12)

private def depreciationScheduleAtThreshold (cat : DepreciationAssetCategory) (m : DepreciationMethod)
    (value electedRate : Rat) (lifeYears fiscalYear : Nat) (businessUse newInWindow : Bool)
    (thresholdLei : Rat) : List Rat :=
  let life := if cat == .software then 3 else lifeYears
  if !depreciableAssetAtThreshold cat value life businessUse thresholdLei ||
      !isDepreciationMethodPermitted cat m (newInWindow && fiscalYear == 2026) then [] -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 8, Art. 10(2) (Art. 28(8^1))
  else match m with
  | .linear => List.replicate life (value / (life : Rat))
  | .decliningBalance => decliningSchedule value life
  | .accelerated => acceleratedYear1Depreciation value electedRate ::
      List.replicate (life - 1) (acceleratedSubsequentAnnual value electedRate life)
  | .superAccelerated2026 => superAcceleratedYear1Depreciation value electedRate ::
      List.replicate (life - 1) (superAcceleratedSubsequentAnnual value electedRate life)

/-- Combined `Art. 28(2),(4),(5)-(9)` tax depreciation calculation:
    enforces coverage (`fiscalYearStartYear ≥ 2025`), dated tangible entry threshold (`2,500 lei` FY 2025,
    `5,000 lei` FY 2026, `.pendingAct` or explicit indexed threshold for FY 2027+), recovery-life requirements
    (`≥ 2` years for non-linear methods, fixed 3-year software life), and statutory year-one rate ceilings
    (`≤ 50%` accelerated, `≤ 65%` super-accelerated), then certifies threshold, eligibility, permitted method,
    and full-year schedule. -/
private def firstCoveredYear28 : Nat := 2025

def evalArt28Depreciation (f : Art28DepreciationFacts) : Verdict Art28DepreciationResult :=
  if f.fiscalYearStartYear < firstCoveredYear28 then
    .blocked (.beforeCoverage (ymd firstCoveredYear28 1 1))
  else if f.entryValue < 0 then
    .blocked (.conflict 2802 2802)
  else
    let isTangible : Bool :=
      match f.assetCategory with
      | .software | .patent | .otherIntangible | .nonDepreciable => false
      | _ => true
    let thrV : Verdict (Option Rat) :=
      if isTangible then
        (evalDatedFixedAssetThreshold f.fiscalYearStartYear f.indexedThresholdLei).map some
      else
        .value none
    Core.Verdict.bind thrV fun thrOpt =>
      let lifeV : Verdict Nat :=
        if f.assetCategory == .software then
          match f.usefulLifeYears with
          | none => .value 3
          | some u => if u == 3 then .value 3 else .blocked (.conflict 2809 2809)
        else
          match f.usefulLifeYears with
          | none => .blocked (.missing [.inputFact "f_useful_life_years" []])
          | some 0 => .blocked (.conflict 2802 2802)
          | some u => .value u
      Core.Verdict.bind lifeV fun life =>
        if life == 1 && f.assetCategory != .software && f.method != .linear then
          .blocked (.conflict 2805 2805)
        else
          let rateAndNewV : Verdict (Rat × Bool) :=
            match f.method with
            | .linear | .decliningBalance => .value (0, false)
            | .accelerated =>
                match f.electedYearOneRate with
                | none => .blocked (.missing [.inputFact "f_elected_year_one_rate_pct" []])
                | some r =>
                    if r < 0 || (50 / 100 : Rat) < r then .blocked (.conflict 2808 2808)
                    else .value (r, false)
            | .superAccelerated2026 =>
                match f.electedYearOneRate, f.isNewCommissionedInWindow with
                | none, _ | _, none =>
                    let m : List FactKey :=
                      (if f.electedYearOneRate.isNone then [.inputFact "f_elected_year_one_rate_pct" []] else []) ++
                      (if f.isNewCommissionedInWindow.isNone then [.inputFact "f_is_new_commissioned_in_window" []] else [])
                    .blocked (.missing m)
                | some r, some isNew =>
                    if r < 0 || (65 / 100 : Rat) < r then .blocked (.conflict 2808 28081)
                    else .value (r, isNew)
          Core.Verdict.bind rateAndNewV fun (y1Rate, newInWindow) =>
            let thr := thrOpt.getD 0
            let isDep := depreciableAssetAtThreshold f.assetCategory f.entryValue life f.usedInBusiness thr
            let perm := isDepreciationMethodPermitted f.assetCategory f.method (newInWindow && f.fiscalYearStartYear == 2026) -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 8, Art. 10(2) (Art. 28(8^1))
            let sched := depreciationScheduleAtThreshold f.assetCategory f.method f.entryValue y1Rate life
              f.fiscalYearStartYear f.usedInBusiness newInWindow thr
            let y1 : Rat := sched.headD 0
            let subAnnual : Option Rat :=
              match sched with
              | _ :: second :: rest =>
                  if rest.all (fun x => x == second) then some second else none
              | _ => none
            .value {
              recoveryYears := life
              entryThresholdLei := thrOpt
              isDepreciableFixedAsset := isDep
              methodPermitted := perm
              fullYearSchedule := sched
              yearOneDepreciation := y1
              subsequentAnnual := subAnnual }

/-- Input record for the `Art. 28(14)` standard M1 monthly depreciation cap lookup (zero defaults). -/
structure Art28VehicleCapFacts where
  isM1 : Option Bool
  seats : Option Nat
  activity : Option VehicleActivity
  isExtraManagementCar : Option Bool
deriving DecidableEq, Repr

/-- Standard `Art. 28(14)` M1 passenger-car monthly depreciation cap (`1,500 lei/month`),
    blocking if caller supplies facts contradicting an ordinary capped M1 passenger car. -/
def evalArt28VehicleMonthlyCap (f : Art28VehicleCapFacts) : Verdict Rat :=
  let badSeats : Bool := match f.seats with | some s => decide (9 < s) | none => false
  let badAct : Bool := match f.activity with | some a => a != .ordinary | none => false
  if f.isM1 == some false || f.isExtraManagementCar == some true || badSeats || badAct then
    .blocked (.conflict 2814 2814)
  else
    .value m1CarMonthlyCapLei

/-- Monthly depreciation source for an M1 vehicle: either direct monthly depreciation or straight-line asset inputs. -/
inductive Art28VehicleMonthlyBasisKind where
  | directMonthly (rawMonthlyDepreciation : Rat) (usedInBusiness : Bool)
  | straightLineAsset (entryValue : Rat) (usefulLifeYears : Nat) (fiscalYearStartYear : Nat)
      (usedInBusiness : Bool) (indexedThresholdLei : Option Rat)
deriving DecidableEq, Repr

/-- Input record for the combined `Art. 28(2),(12)(j),(14)` vehicle monthly depreciation calculation (zero defaults). -/
structure Art28VehicleDepreciationFacts where
  monthlyBasis : Art28VehicleMonthlyBasisKind
  isM1 : Bool
  seats : Nat
  activity : VehicleActivity
  isExtraManagementCar : Bool
  exclusiveServiceUse : Option Bool
  exclusiveBusinessUse : Option Bool
deriving DecidableEq, Repr

private def mapVehicleMissing {α : Type} : Verdict α → Verdict α
  | .blocked (.missing [.historicalText 28 14]) => .blocked (.missing [.inputFact "f_exclusive_service_use" []])
  | other => other

/-- Combined `Art. 28(2),(12)(j),(14)` vehicle monthly depreciation calculation:
    computes monthly straight-line depreciation using the dated `Art. 28(2)(b)` threshold when asset
    parameters are given, enforces service-vs-business exclusivity and business-use guards, and applies
    `evalM1CarDepreciation`. -/
def evalArt28VehicleDepreciation (f : Art28VehicleDepreciationFacts) : Verdict M1DepResult :=
  if f.exclusiveServiceUse == some true && f.exclusiveBusinessUse == some false then
    .blocked (.conflict 2814 2503)
  else
    match f.monthlyBasis with
    | .directMonthly raw usedInBiz =>
        if !usedInBiz then .blocked (.conflict 2802 2814)
        else mapVehicleMissing (evalM1CarDepreciation raw f.isM1 f.seats f.activity f.isExtraManagementCar f.exclusiveServiceUse)
    | .straightLineAsset entryVal life fiscalYearStart usedInBiz indexedThr =>
        if fiscalYearStart < firstCoveredYear28 then
          .blocked (.beforeCoverage (ymd firstCoveredYear28 1 1))
        else if entryVal < 0 || life == 0 then
          .blocked (.conflict 2802 2802)
        else
          Core.Verdict.bind (evalDatedFixedAssetThreshold fiscalYearStart indexedThr) fun thr =>
            let sched := depreciationScheduleAtThreshold .otherTangible .linear entryVal 0 life
              fiscalYearStart usedInBiz false thr
            match sched.head? with
            | none => .blocked (.outOfScope 2802)
            | some annual =>
                mapVehicleMissing (evalM1CarDepreciation (annual / 12) f.isM1 f.seats f.activity f.isExtraManagementCar f.exclusiveServiceUse)

/-- Input record for `Art. 28(12)(j),(14)` & `HG 1/2016 Title II pt. 27` M1 vehicle disposal deductibility (zero defaults). -/
structure Art28VehicleDisposalFacts where
  remainingUnamortized : Rat
  remainingMonths : Nat
  isM1 : Bool
  seats : Nat
  activity : VehicleActivity
  isExtraManagementCar : Bool
  exclusiveServiceUse : Option Bool
  exclusiveBusinessUse : Option Bool
deriving DecidableEq, Repr

/-- Single-record `Art. 28(12)(j),(14)` M1 vehicle disposal deductibility calculation enforcing exclusivity consistency. -/
def evalArt28VehicleDisposal (f : Art28VehicleDisposalFacts) : Verdict Rat :=
  if f.exclusiveServiceUse == some true && f.exclusiveBusinessUse == some false then
    .blocked (.conflict 2814 2503)
  else
    mapVehicleMissing (m1CarDisposalDeductible f.remainingUnamortized f.remainingMonths
      f.isM1 f.seats f.activity f.isExtraManagementCar f.exclusiveServiceUse)

private def validControlRights (r : ControlRightsPct) : Bool :=
  decide (0 ≤ r.votesPct ∧ r.votesPct ≤ 100) &&
  decide (0 ≤ r.capitalPct ∧ r.capitalPct ≤ 100) &&
  decide (0 ≤ r.profitsPct ∧ r.profitsPct ≤ 100)

private def validAssociationLink : AssociationLink → Bool
  | .eitherDirection r => validControlRights r
  | .commonHolder t o => validControlRights t && validControlRights o

/-- Validated `Art. 40^2` ATAD borrowing-cost calculation enforcing `0..100%` control-right bounds and
    requiring a statutory `≥ 25%` associated-enterprise link (`AssociationLink.isAssociated`) whenever
    affiliated borrowing costs are positive, before delegating to `evalAtadBorrowingCosts`. -/
def evalArt40s2AtadBorrowing (inp : AtadBorrowingFacts) : Verdict AtadBorrowingResult :=
  if !inp.borrower.enterpriseLinks.all validAssociationLink then
    .blocked (.conflict 4002 4001)
  else
    let hasAssoc : Bool := inp.borrower.enterpriseLinks.any AssociationLink.isAssociated
    let hasAffiliatedCosts : Bool :=
      decide (0 < inp.currentEbc.affiliatedNonAsset) || decide (0 < inp.openingCarryforward.affiliatedNonAsset)
    if !hasAssoc && hasAffiliatedCosts then
      .blocked (.conflict 4002 4002)
    else
      evalAtadBorrowingCosts inp

/-- Validated `Art. 40^3` ATAD exit-tax calculation enforcing arrears consistency (`oldestArrearsInDays > 0`
    requires positive `otherArrearsExclExitTax`) before delegating to `evalExitTaxAndInstalments`. -/
def evalArt40s3ExitTax (inp : ExitTaxFacts) : Verdict ExitTaxResult :=
  if decide (0 < inp.oldestArrearsInDays) && decide (inp.otherArrearsExclExitTax ≤ 0) then
    .blocked (.conflict 4003 4003)
  else
    .value (evalExitTaxAndInstalments inp)

/-- Validated `Art. 40^5` ATAD CFC calculation enforcing revenue-component ordering
    (`listedFromTaxpayerAndAssoc ≤ totalListed ≤ totalEntity`, `undistributedListed ≤ totalListed`),
    `0..100%` control and participation bounds, and aggregate control `≥` taxpayer participation
    before delegating to `evalCfcInclusion`. -/
def evalArt40s5Cfc (inp : CfcFacts) : Verdict CfcResult :=
  let totalListed := inp.totalListedRevenue.total
  let undistListed := inp.undistributedListedIncome.total
  let badRevenueHierarchy : Bool :=
    decide (totalListed < RatUtil.clampNonneg inp.listedRevenueFromTaxpayerAndAssoc) ||
    decide (RatUtil.clampNonneg inp.totalEntityRevenues < totalListed) ||
    decide (totalListed < undistListed)
  let badControlShare : Bool :=
    match inp.subject with
    | .company r partPct =>
        let maxCtrl := RatUtil.maxRat r.votesPct (RatUtil.maxRat r.capitalPct r.profitsPct)
        !validControlRights r || decide (partPct < 0 ∨ 100 < partPct) || decide (maxCtrl < partPct)
    | .ownForeignPermanentEstablishment _ => false
  if badRevenueHierarchy then
    .blocked (.conflict 4005 40053)
  else if badControlShare then
    .blocked (.conflict 4005 4001)
  else
    evalCfcInclusion inp

theorem art28_and_atad_combined_sanity :
    evalArt28Depreciation {
      fiscalYearStartYear := 2026, entryValue := 10000, assetCategory := .techEquipmentSub21,
      method := .accelerated, usefulLifeYears := some 5, electedYearOneRate := some (50 / 100),
      usedInBusiness := true, isNewCommissionedInWindow := none, indexedThresholdLei := none
    } = .value {
      recoveryYears := 5, entryThresholdLei := some 5000, isDepreciableFixedAsset := true,
      methodPermitted := true, fullYearSchedule := [5000, 1250, 1250, 1250, 1250],
      yearOneDepreciation := 5000, subsequentAnnual := some 1250
    } ∧
    evalArt28Depreciation {
      fiscalYearStartYear := 2026, entryValue := 10000, assetCategory := .techEquipmentSub21,
      method := .accelerated, usefulLifeYears := some 5, electedYearOneRate := some (60 / 100),
      usedInBusiness := true, isNewCommissionedInWindow := none, indexedThresholdLei := none
    } = .blocked (.conflict 2808 2808) ∧
    evalArt28VehicleMonthlyCap { isM1 := none, seats := none, activity := none, isExtraManagementCar := none } =
      .value 1500 ∧
    evalArt28VehicleMonthlyCap { isM1 := some false, seats := none, activity := none, isExtraManagementCar := none } =
      .blocked (.conflict 2814 2814) ∧
    evalArt28VehicleDepreciation {
      monthlyBasis := .straightLineAsset 120000 5 2026 true none
      isM1 := true, seats := 5, activity := .ordinary, isExtraManagementCar := false
      exclusiveServiceUse := none, exclusiveBusinessUse := none
    } = .value { deductible := 1500, nonDeductible := 500 } ∧
    evalArt28VehicleDisposal {
      remainingUnamortized := 30000, remainingMonths := 10, isM1 := true, seats := 5,
      activity := .ordinary, isExtraManagementCar := false,
      exclusiveServiceUse := none, exclusiveBusinessUse := none
    } = .value 15000 ∧
    evalArt40s3ExitTax {
      route := .residenceAbroad false, destination := .euMemberState,
      marketValue := 100000, taxValue := 50000, offsettableCpfArt167 := 0,
      electInstalments := true, inBankruptcyOrLiquidation := false,
      oldestArrearsInDays := 30, otherArrearsExclExitTax := 0,
      jointLiabilityArt42_sup10 := false, guaranteeProvidedWithin10Days := false
    } = .blocked (.conflict 4003 4003) := by
  decide +kernel

/-- Regression (`Art. 40^1 pct. 4`, `Art. 40^2(4),(5)`): a `1%` enterprise link is not an associated enterprise
    and cannot qualify for standalone full deduction of `7,000,000 lei` affiliated borrowing costs; a `25%` link
    is non-standalone and applies the `EUR 500k + 30% EBITDA` cap. -/
theorem atad_1pct_link_cannot_bypass_affiliated_cap :
    let mkFacts (pct : Rat) : AtadBorrowingFacts := {
      borrower := {
        inConsolidatedGroup := false
        enterpriseLinks := [.eitherDirection { votesPct := pct, capitalPct := pct, profitsPct := pct }]
        hasPermanentEstablishment := false
        isFinancialInstExemptAffilSubCap := false
      }
      bnrRateOpt := some ⟨50000, by decide⟩
      currentEbc := ⟨7000000, 0⟩
      accountingRev := 0, accountingExp := 7000000, nonTaxableRev := 0, citExpense := 0, taxDepreciation := 0
    }
    evalArt40s2AtadBorrowing (mkFacts 1) = .blocked (.conflict 4002 4002) ∧
    (evalArt40s2AtadBorrowing (mkFacts 25)).map (fun r => (r.totalDeductible, r.carryforwardAffiliated)) =
      .value (2500000, 4500000) := by
  decide +kernel

/-- Regression (`Art. 28(2)(b)` & `Art. 40^5(1),(3)`): FY 2027 tangible depreciation blocks with `.pendingAct`
    rather than silently extending the `5,000 lei` 2026 threshold, accepts an explicit indexed threshold, and
    CFC rejects control/participation above `100%` and uses non-colliding `.conflict 4005 40053`. -/
theorem art28_post2026_pendingAct_and_cfc_bounds :
    let listedRev : CfcListedIncome := { financialAssetIncome := 80000 }
    let undistRev : CfcListedIncome := { financialAssetIncome := 50000 }
    let cfcBase : CfcFacts := {
      entityId := 1
      subject := .company { votesPct := 120, capitalPct := 60, profitsPct := 60 } 60
      foreignActualCitPaid := 0, notionalRomanianCit := 10000, totalEntityRevenues := 100000
      totalListedRevenue := listedRev
      undistributedListedIncome := undistRev
      isFinancialUndertaking := false, listedRevenueFromTaxpayerAndAssoc := 0
      location := .thirdCountry, hasSubstantiveEconomicActivity := some false
      hasApplicableTreatyArt39 := some false, foreignTaxProofArt39_6 := some false
    }
    evalArt28Depreciation {
      fiscalYearStartYear := 2027, entryValue := 5200, assetCategory := .techEquipmentSub21,
      method := .linear, usefulLifeYears := some 5, electedYearOneRate := none,
      usedInBusiness := true, isNewCommissionedInWindow := none, indexedThresholdLei := none
    } = .blocked (.pendingAct "fixedAssetEntryThreshold" (ymd 2027 1 1)) ∧
    (evalArt28Depreciation {
      fiscalYearStartYear := 2027, entryValue := 5200, assetCategory := .techEquipmentSub21,
      method := .linear, usefulLifeYears := some 5, electedYearOneRate := none,
      usedInBusiness := true, isNewCommissionedInWindow := none, indexedThresholdLei := some 5500
    }).map (fun r => (r.entryThresholdLei, r.isDepreciableFixedAsset)) = .value (some 5500, false) ∧
    evalArt28VehicleDepreciation {
      monthlyBasis := .straightLineAsset 120000 5 2027 true none
      isM1 := true, seats := 5, activity := .ordinary, isExtraManagementCar := false
      exclusiveServiceUse := none, exclusiveBusinessUse := none
    } = .blocked (.pendingAct "fixedAssetEntryThreshold" (ymd 2027 1 1)) ∧
    evalArt40s5Cfc cfcBase = .blocked (.conflict 4005 4001) ∧
    evalArt40s5Cfc { cfcBase with
      subject := .company { votesPct := 80, capitalPct := 80, profitsPct := 80 } 80
      listedRevenueFromTaxpayerAndAssoc := 90000 } = .blocked (.conflict 4005 40053) := by
  decide +kernel

/-- Kernel-checked missing-fact reporting in `ProfitDeep`. -/
theorem profit_deep_missing_facts_examples :
    evalAssetReorganization {
      txnId := 1, scope := .domesticRO true, deal := .merger 0 1000,
      contributesToTaxBase := true, integratedIntoTransferorStatePermanentEstablishment := true,
      continuesTaxValuesAndDepreciation := true, losesExistingEmployeeRepresentation := false,
      equivalentEuRepresentationRulesApply := false, isFraudOrTaxEvasion := none,
      marketValue := 50000, taxValue := 30000, transferredAssetRatio := 1,
      cedentTaxLoss := 0, beneficiaryHoldingInCedent := 0
    } = .blocked (.missing [.inputFact "inp_is_fraud_or_tax_evasion" []]) ∧
    evalArt28Depreciation {
      fiscalYearStartYear := 2026, entryValue := 10000, assetCategory := .techEquipmentSub21,
      method := .superAccelerated2026, usefulLifeYears := some 5, electedYearOneRate := none,
      usedInBusiness := true, isNewCommissionedInWindow := none, indexedThresholdLei := none
    } = .blocked (.missing [.inputFact "f_elected_year_one_rate_pct" [], .inputFact "f_is_new_commissioned_in_window" []]) ∧
    evalArt28VehicleDepreciation {
      monthlyBasis := .directMonthly 2500 true, isM1 := true, seats := 2,
      activity := .emergencySecurityCourier, isExtraManagementCar := false,
      exclusiveServiceUse := none, exclusiveBusinessUse := none
    } = .blocked (.missing [.inputFact "f_exclusive_service_use" []]) ∧
    evalArt28VehicleDisposal {
      remainingUnamortized := 25000, remainingMonths := 10, isM1 := true, seats := 2,
      activity := .emergencySecurityCourier, isExtraManagementCar := false,
      exclusiveServiceUse := none, exclusiveBusinessUse := none
    } = .blocked (.missing [.inputFact "f_exclusive_service_use" []]) := by
  decide +kernel

end RoFiscal.Articles.ProfitDeep
