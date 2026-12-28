-- ABOUTME: Authoritative Gold engine for Tier 3 Lane P (Fiscal Code Title IV PIT & Title V SSC residue + Legea 202/2026 CEI).
-- ABOUTME: Resolves all 13 arbitrated divergences against verbatim T05, T06 & Legea 202/2026, pins 270 live cites, and proves universal invariants.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Parameters.Investment
import RoFiscal.Articles.Art153_183_Cass
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Corpus.BatchCProvenance
import RoFiscal.Articles.Art58_72s1
import RoFiscal.Articles.Art68
import RoFiscal.Articles.Art68s1_73
import RoFiscal.Articles.Art78_82
import RoFiscal.Articles.Art83_98
import RoFiscal.Articles.Art84
import RoFiscal.Articles.Art116_131
import RoFiscal.Articles.Art118_123
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 Digests from `T05.tree` & `T06.tree`, 2026-12-10 Snapshot)

Pins ALL **270** active, unique, unrepealed Fiscal Code nodes across **47** distinct articles:
- **Title IV (`T05.tree`)**: **182** active nodes across **30** articles
  (`Arts. 59, 62, 63, 64, 65, 68, 68^1, 68^2, 68^3, 69, 69^1, 69^2, 72, 72^1, 73,`
  `84, 84^1, 85, 118, 121, 122, 123, 123^1, 124, 125, 126, 128, 129, 130, 131`).
- **Title V (`T06.tree`)**: **88** active nodes across **17** articles = **74** core lane nodes
  (`Arts. 136, 137, 150, 151, 153, 174, 174^1, 180, 182^1, 216, 218, 220^8`) plus **14** directly
  governing companion nodes (`Arts. 135^1(1)-(3), 138, 148(1)-(4), 156, 170(1)-(5)`).
- **Deferred 2027 Act (`Legea nr. 202/2026`, MO 865 / 2026-10-15)**: raw HTML SHA-256 verified
  against `RoFiscal.Corpus.BatchCProvenance.findBatchCSuppActPin "legea_202_2026"`.
-/

/-- All 182 active Title IV (`T05`) nodes covered by `PitSscResidual` (30 articles). -/
def pitSscResidual_t05_cites : List Cite := [
  { art :=  5900, para :=  100, textSha := 0xc86c7ac11db2cfb7e3b68ea36b7ddf84de0d8d3e8496011b60ee44ca507bef29 }, -- Art. 59(1)
  { art :=  5900, para :=  200, textSha := 0xdfd1700d9a93cb581a86ab59b9e38a0d13f1ab7d779de76320d9b59a772970fa }, -- Art. 59(2)
  { art :=  5900, para :=  201, textSha := 0x173bc54a27733caed2f550db76b02c23328b69ba5b8ed3d1a12b83e50f3c9a53 }, -- Art. 59(2^1)
  { art :=  5900, para :=  300, textSha := 0xeea3de68d176e32e3ae41dc3bb2ad446eed3776fd1403628738cd1f4489b1dee }, -- Art. 59(3)
  { art :=  5900, para :=  400, textSha := 0x3486ff0b1012eb7d197fcfd778a58e90400128996dad7ab936c6c558f3b82851 }, -- Art. 59(4)
  { art :=  5900, para :=  500, textSha := 0x17de3780eec044d20647e6906a18b7fb4eeff739a660d81f807b5ac5ae42d7c8 }, -- Art. 59(5)
  { art :=  5900, para :=  600, textSha := 0x7381e68f9a08a14ec2a9fad5e5febd60373defad139d7ea3795e6dec53f449c8 }, -- Art. 59(6)
  { art :=  5900, para :=  700, textSha := 0x9a0974306103958a1598576dd8601e9f86553305a04793079376d1516d684f03 }, -- Art. 59(7)
  { art :=  6200, para :=    0, textSha := 0xae736f539bd8e83ddec9e701feb1a52dd131fdb575d91dfd7410a460091dc37d }, -- Art. 62
  { art :=  6300, para :=  100, textSha := 0x5f2899d71d955c91fac11585cb23f9c90100c80d6b6faa9f67c8edb622d57121 }, -- Art. 63(1)
  { art :=  6300, para :=  200, textSha := 0xe27643974964934096ddbf691445b137732b6ab52af62f49a102c5cc7e6601c1 }, -- Art. 63(2)
  { art :=  6300, para :=  300, textSha := 0x82c88de734d630c999f85dace6c7166f94c2e4e5529984ba186aa6c6c838f019 }, -- Art. 63(3)
  { art :=  6300, para :=  400, textSha := 0x07ea0c7c7f32e1db206bb41afee4e010a802cccef4c74fc3a04d6259b607e4f4 }, -- Art. 63(4)
  { art :=  6400, para :=  100, textSha := 0xc608a857bd46fcf2688c272affcbb390ca997a4db1c384f1414ff89e023b9bde }, -- Art. 64(1)
  { art :=  6400, para :=  200, textSha := 0x76902e36c8cc8fb70e4754beb799b67fd6853a52b5165e8d5b022e9a5f055230 }, -- Art. 64(2)
  { art :=  6500, para :=  100, textSha := 0xae188086594d31e9aa7bc0198a5d912d3dfd71036edabd07d261a14d1132edc2 }, -- Art. 65(1)
  { art :=  6500, para :=  200, textSha := 0x089ad592863aa858ef2d5eb39837c4632ef70752085e41b85d507b60fbdc81d5 }, -- Art. 65(2)
  { art :=  6800, para :=  100, textSha := 0x7dc12a92f9460237a78c5ad310c974c0e46b5ab84fb3f940976d2af27a59efb7 }, -- Art. 68(1)
  { art :=  6800, para :=  200, textSha := 0x37cf175c04f8defc315412a14c106b0325afc34526366121fa36b3359fdc87d0 }, -- Art. 68(2)
  { art :=  6800, para :=  300, textSha := 0xaf9920c15d64416bd11151a612b343411b0fc5fafe7b00a4e5056fe1d79454fc }, -- Art. 68(3)
  { art :=  6800, para :=  400, textSha := 0x86a58c18d746a45760fee1757b8aeb2be4001784cc3cf7902d6f11c82d95b4bd }, -- Art. 68(4)
  { art :=  6800, para :=  401, textSha := 0xf58921464414eed07ba45ad4260f7f49bf67a921940608762245304e732348c9 }, -- Art. 68(4^1)
  { art :=  6800, para :=  402, textSha := 0x74f1d205ffa477d3d57b5e3145374386fb820ac0da3da1ac9307ca9ee0ba69e1 }, -- Art. 68(4^2)
  { art :=  6800, para :=  500, textSha := 0x80e5c7594160c5b4c7c97c2eb8956e736fd7d63e8ec429e702a6662310ed99a3 }, -- Art. 68(5)
  { art :=  6800, para :=  600, textSha := 0x2d43aaba61f5d6e09d822ad07294e40d0708ffea3240160d832a3b7b6e4d7384 }, -- Art. 68(6)
  { art :=  6800, para :=  700, textSha := 0x8bb478632a1c7fb7c9fcc782644c629353cc5d2f5025549a4b204e68de44dc30 }, -- Art. 68(7)
  { art :=  6800, para :=  701, textSha := 0xe5bb308c2c044963af07d4ad39d96ac595bf56a3b170cbd0fe747544dc5a2611 }, -- Art. 68(7^1)
  { art :=  6800, para :=  800, textSha := 0xa428bf0c179677a26e3d123e8c9de2771371554c4728dcc9dc6f6672edb4cf5c }, -- Art. 68(8)
  { art :=  6800, para :=  900, textSha := 0x11a30c90bc189704793058d3cbd5716e72afc687cffb0b7b8620745e8865b3a6 }, -- Art. 68(9)
  { art :=  6801, para :=  100, textSha := 0xb5e7982054062f2398d43e82aeff35de0557d451f7fb85c05be5cd04c23532fd }, -- Art. 68^1(1)
  { art :=  6801, para :=  200, textSha := 0x7f60d05f0521916746aeb59c850e6506ed4c832fa2877a2fee5db89cfddfccf9 }, -- Art. 68^1(2)
  { art :=  6801, para :=  300, textSha := 0x0a71abd99744ad5233e510fba2089a60fe5a6d2c6bf21323cdeaa7816e8c0f87 }, -- Art. 68^1(3)
  { art :=  6801, para :=  400, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c }, -- Art. 68^1(4)
  { art :=  6801, para :=  500, textSha := 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5 }, -- Art. 68^1(5)
  { art :=  6801, para :=  600, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df }, -- Art. 68^1(6)
  { art :=  6802, para :=  100, textSha := 0x12d7e2c5091afb5aa46e498e2feea96b8024eef6d4f96feff823435426edde25 }, -- Art. 68^2(1)
  { art :=  6802, para :=  200, textSha := 0x3601240372833b14251aef52b444dec9cdeb702ae6ff4db3288429dfc559f7ec }, -- Art. 68^2(2)
  { art :=  6802, para :=  300, textSha := 0xf4cf3c09ba8536b2ef636136869a49df3a485fe1195a37fcd53ca39b6e48eed3 }, -- Art. 68^2(3)
  { art :=  6802, para :=  400, textSha := 0xc61ef0f8cdbc6059ee00abd2ee76270359afc173b61d8258f624191874a4073d }, -- Art. 68^2(4)
  { art :=  6802, para :=  500, textSha := 0x74a29740623dada5f1f0955866fd93f4599aeb3cdda6730b7dad2b2317f7288c }, -- Art. 68^2(5)
  { art :=  6803, para :=  100, textSha := 0xa239a2ef575cc284284a755b528a4f5547a96b257b3df663b7f0f24c7e082df6 }, -- Art. 68^3(1)
  { art :=  6803, para :=  200, textSha := 0xcafc3ad6cb584726bf754ca4542dd75ba685db86dd20db8ca1107275eba03132 }, -- Art. 68^3(2)
  { art :=  6803, para :=  300, textSha := 0x997dca44a2a3914dae04076314776e082d516414c0b92c578b92d7c18937969f }, -- Art. 68^3(3)
  { art :=  6803, para :=  400, textSha := 0x5b96b74fc047bf38da7fc70bd0741fd2907a8dac8d86317a98908be4c1c2fec4 }, -- Art. 68^3(4)
  { art :=  6803, para :=  500, textSha := 0xf3f30e3e8c978438bf38306c31fe3675e796f528d7a24062549893860683313e }, -- Art. 68^3(5)
  { art :=  6803, para :=  600, textSha := 0x96e0fedca01a1350498b852ef4b7e4080974cb52191a601a13b1c5f143ab9bbe }, -- Art. 68^3(6)
  { art :=  6803, para :=  700, textSha := 0xd6567264abf23a9f36bf70eb57bf70317774e8c3c117bd10371ccd6f2b84198a }, -- Art. 68^3(7)
  { art :=  6803, para :=  800, textSha := 0x4717703248ac80205a5b5222b95f165bf278cc7cae13f487c95c13dfe1c72709 }, -- Art. 68^3(8)
  { art :=  6803, para :=  900, textSha := 0xd3bff705b2c9bb1112ae4f0f1ca88019735ae700426c5151662cace71383836e }, -- Art. 68^3(9)
  { art :=  6803, para := 1000, textSha := 0xdfe18e88a69c4ceec0d5c73bac23dfe8494cb28ede782eaccf3e6233e602bb84 }, -- Art. 68^3(10)
  { art :=  6803, para := 1100, textSha := 0x7f3951d7cce02c85b893af3ae10a8d19d38b2c468201261d86cb17470680e1f0 }, -- Art. 68^3(11)
  { art :=  6803, para := 1200, textSha := 0xcdfd9122892f184c4596019f4133cfa8f8bec84ac174751e736beb31ef8ef002 }, -- Art. 68^3(12)
  { art :=  6900, para :=  100, textSha := 0x85224978b6d41f3a1385420e9b583d04b13b8d781ee055c79977f8ce7a9d81fc }, -- Art. 69(1)
  { art :=  6900, para :=  200, textSha := 0x649ff7c54e6a314382189f5aa16f518d7034e83774f59fb802a3fa9f47607ac7 }, -- Art. 69(2)
  { art :=  6900, para :=  300, textSha := 0xdd52b607f8918911c26843e4f2dc30cc2612865ba5542127a3e8572ea3f62101 }, -- Art. 69(3)
  { art :=  6900, para :=  400, textSha := 0x5bb8bdffad00ccbb6e4181109c04c594c72b558c4446619d6ed2463688d97e4d }, -- Art. 69(4)
  { art :=  6900, para :=  500, textSha := 0xd1ac4e9a544ab4f7685b337e458d1a70e30e50cb8f3652205765bc70c6a5680b }, -- Art. 69(5)
  { art :=  6900, para :=  600, textSha := 0xedd4703308ac99696353ea3d07b2a7e56c5f78a151220d5b7b202637a68ac8e5 }, -- Art. 69(6)
  { art :=  6900, para :=  700, textSha := 0xda3104589f266774013d2ab9bac724720aced53296d5f1b2f667fa72473b8b2e }, -- Art. 69(7)
  { art :=  6900, para :=  800, textSha := 0x51bf774bae1ab6fbb0b84874002fb2aa926eb240d681b3f4c7b814a2ee0554d8 }, -- Art. 69(8)
  { art :=  6900, para :=  900, textSha := 0xd8eb47574cee1cf6056bee82efe75f0e7446dd4ea6980816950c8d186087624e }, -- Art. 69(9)
  { art :=  6900, para := 1000, textSha := 0xf57cd28909d64c37336bc013d9c052efd13571b894aaaa81e070e82608ffd6bc }, -- Art. 69(10)
  { art :=  6900, para := 1100, textSha := 0x5eec4d496e6cda1c887ac962ea5454037a9a70df529c94fc413cdbd69b8e51e7 }, -- Art. 69(11)
  { art :=  6901, para :=  100, textSha := 0xfa6f39e42c0d8c41de2985aa3e497a2c0895ddb30112127ef859f0452ce44e2e }, -- Art. 69^1(1)
  { art :=  6901, para :=  200, textSha := 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4 }, -- Art. 69^1(2)
  { art :=  6901, para :=  300, textSha := 0xbc5ed3072987c1d030951084ad22ca0457f62ed1e322d0213c596bb6921b9e7c }, -- Art. 69^1(3)
  { art :=  6902, para :=  100, textSha := 0x3148d016ec713b576096142ab91fc397eff9164d6fd60171814242790f3195a9 }, -- Art. 69^2(1)
  { art :=  6902, para :=  200, textSha := 0x5fdbb0c925a762fcc7434d3dad28cfdf7ca08aaf91f56c3ca53b8db836152d5b }, -- Art. 69^2(2)
  { art :=  7200, para :=  100, textSha := 0xd46c2b0a47d5fe8b62d41f8f7465c3fba39bf87ee8adff3be313c844aa65f472 }, -- Art. 72(1)
  { art :=  7200, para :=  200, textSha := 0xa5f4af2bf446edc8cdfeb2d749b06171453dde5d2b02319477f3dfa6d26a94dd }, -- Art. 72(2)
  { art :=  7200, para :=  300, textSha := 0x573c9c732ad3e024047793535aa855ffe7c0f900ee0f0801cbd05ad4125931cb }, -- Art. 72(3)
  { art :=  7200, para :=  400, textSha := 0x718073689d3d4737f98efbe88741ce018fcbea226c153e6addd8e7fee67e636e }, -- Art. 72(4)
  { art :=  7200, para :=  500, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c }, -- Art. 72(5)
  { art :=  7200, para :=  600, textSha := 0x9193f401abf5ab0c37283ca5291701c2a7094bec203d91184e3b221d8da779f5 }, -- Art. 72(6)
  { art :=  7200, para :=  700, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df }, -- Art. 72(7)
  { art :=  7201, para :=  100, textSha := 0x50cf32c70d9d72fab525ed7adf19b68995f97f2200631a90c9f213b0b87549e2 }, -- Art. 72^1(1)
  { art :=  7201, para :=  200, textSha := 0xca9f53e33f9048800b7f8cb776e77555627986ed6727b9c5769f7bf0addd98c4 }, -- Art. 72^1(2)
  { art :=  7201, para :=  300, textSha := 0xd095fe6971c6d99b808de97eb499467e70bad9221c40bad1d3af523d34ce05bb }, -- Art. 72^1(3)
  { art :=  7201, para :=  400, textSha := 0x1a0c2487974c39291151068e5249033ebce840cf73e355ef1e76e17d6a0997cc }, -- Art. 72^1(4)
  { art :=  7300, para :=  100, textSha := 0x126e9041dfc1bc12826bb7871b906fb9094d1783551c6642cb08a21b22b6b829 }, -- Art. 73(1)
  { art :=  7300, para :=  200, textSha := 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4 }, -- Art. 73(2)
  { art :=  7300, para :=  300, textSha := 0xfff9e19ea4e8d314a721e4a5120081327af6034d9300af5c6986cbb11fef6b07 }, -- Art. 73(3)
  { art :=  7300, para :=  400, textSha := 0x784981cc568994c703b5861601edc17e98928f55dafc9ab55cc9e6f469a38ac1 }, -- Art. 73(4)
  { art :=  8400, para :=  100, textSha := 0x8c90143fd66170a8fb120520f09b6f84ec9f98f59ac171257cd115533d04df3f }, -- Art. 84(1)
  { art :=  8400, para :=  200, textSha := 0x49fad4433dca93eb47750eeb084a020970c0b894e8fc49140edb594eaee70342 }, -- Art. 84(2)
  { art :=  8400, para :=  300, textSha := 0x1fd74c8b1cc6dc83c7cc9f748c6808c24912642286282ff713f7ae08398b88c9 }, -- Art. 84(3)
  { art :=  8400, para :=  301, textSha := 0xe815167571d21709919b666989fd5292ae7fa12849e552c57dedf351a6b5251a }, -- Art. 84(3^1)
  { art :=  8400, para :=  400, textSha := 0xc5bfcf4267b042a17451d0feeb2dc51b9f0a9ac3d18df09d846c0f01c7397777 }, -- Art. 84(4)
  { art :=  8400, para :=  500, textSha := 0xd4a1d09c5454464e203f6431293f34fa88dac2589f6dd84f801405852cb9cdfe }, -- Art. 84(5)
  { art :=  8400, para :=  600, textSha := 0x9e0d05895a152ba1d4aacd6f7ce1ed93b7a4d9ddc2d3cc6bdb0401d6fa327e15 }, -- Art. 84(6)
  { art :=  8400, para :=  700, textSha := 0x8efeed185aa3895bca546a94e70fec42fea26b58d5a8d5b11a83c9a10ffd0cc1 }, -- Art. 84(7)
  { art :=  8400, para :=  800, textSha := 0x783fc2e56f89fe9e3d2b51d2992c2e10f38c11fb1b3e94742dc53669be895fc8 }, -- Art. 84(8)
  { art :=  8400, para :=  900, textSha := 0x72686a9baed59ee9b8bac916955b9b281c217783f816cb62171e8ba247f2ed25 }, -- Art. 84(9)
  { art :=  8400, para := 1000, textSha := 0xade6965bba6811d82107a9f4ed92b82f305afd05dfae3a31eeba744b504289ef }, -- Art. 84(10)
  { art :=  8401, para :=  100, textSha := 0xbb19f9706d5fd4802144cc2e05cb2425021e8ec333318c3dd9eeb4b5c2761559 }, -- Art. 84^1(1)
  { art :=  8401, para :=  200, textSha := 0x6394c9f7e49f3f3f17d00cbcceab6da35b77b80f33c757146ab8edca9dfbd781 }, -- Art. 84^1(2)
  { art :=  8401, para :=  300, textSha := 0xec8878862786ed7f50e7178ef8ac9b4263a262d06907eba21f000a9668ff39b6 }, -- Art. 84^1(3)
  { art :=  8401, para :=  400, textSha := 0xb37bf06c96ad24ea6fd8225e16a3369a4b217b0bf298edeb70cf70cdd970c259 }, -- Art. 84^1(4)
  { art :=  8401, para :=  500, textSha := 0x1f835980faa04782a7a3cd494d3acdee77523e534a91411392b5cbe7f6b48ae0 }, -- Art. 84^1(5)
  { art :=  8401, para :=  600, textSha := 0x2938f262de5b561ec6f393e903830c642a5ab4cb0052ece945009d1e35756f4c }, -- Art. 84^1(6)
  { art :=  8401, para :=  700, textSha := 0xfa321eca9be90c209f253f01081199b4b7e236c87fd13c8c1b6b5938ed7140df }, -- Art. 84^1(7)
  { art :=  8401, para :=  800, textSha := 0x204a7f418f5c0d0b53667e56c532e6cc940fdc4c8f19a700507944f08bb243ea }, -- Art. 84^1(8)
  { art :=  8401, para :=  900, textSha := 0xcf27ea3d3d0d00281301adeaff84cc949e2342533cf6dec40745fc4a332c8556 }, -- Art. 84^1(9)
  { art :=  8500, para :=  100, textSha := 0x154fceaa4407933d019298d2e23da21100735f8db88c719464cb1e318f287403 }, -- Art. 85(1)
  { art :=  8500, para :=  200, textSha := 0x157da73a20f23f04944b7ddf053f9bb8833c187b8274830dfbc329365193a169 }, -- Art. 85(2)
  { art :=  8500, para :=  300, textSha := 0x997dca44a2a3914dae04076314776e082d516414c0b92c578b92d7c18937969f }, -- Art. 85(3)
  { art :=  8500, para :=  400, textSha := 0x5b96b74fc047bf38da7fc70bd0741fd2907a8dac8d86317a98908be4c1c2fec4 }, -- Art. 85(4)
  { art :=  8500, para :=  500, textSha := 0x646b6f087f93a061e751021ead3121a1ac4fe80df8d2ef7d7c6ea4734811fcf7 }, -- Art. 85(5)
  { art :=  8500, para :=  600, textSha := 0x96e0fedca01a1350498b852ef4b7e4080974cb52191a601a13b1c5f143ab9bbe }, -- Art. 85(6)
  { art :=  8500, para :=  700, textSha := 0x45804da624e4928f4b06efaf52d0a30c47a7573bd4287b38654a3c6ce783e6a4 }, -- Art. 85(7)
  { art :=  8500, para :=  800, textSha := 0x8388e02f0a0cbc7d8a2e6880aed42a5abedb56bc9693c1ac8c537bf8357421a9 }, -- Art. 85(8)
  { art :=  8500, para :=  900, textSha := 0x97d4809440a1dd904c4bd3dbd8b39f4979470ec10913315c7053657feefe76a2 }, -- Art. 85(9)
  { art :=  8500, para := 1000, textSha := 0xd3bff705b2c9bb1112ae4f0f1ca88019735ae700426c5151662cace71383836e }, -- Art. 85(10)
  { art :=  8500, para := 1100, textSha := 0xc0889ad545320e13828a67a862991074cc1b6ad5b9e5fd8f65dac3bdee1484a1 }, -- Art. 85(11)
  { art := 11800, para :=  100, textSha := 0xd05b2634deb415c20bea3bf35a16a636bafda160e733c213bb4689eb689df7c9 }, -- Art. 118(1)
  { art := 11800, para :=  200, textSha := 0x837e799f76f7442a2863782e30b40f33f7541dc8afda2efab43770ee4c4b811c }, -- Art. 118(2)
  { art := 11800, para :=  201, textSha := 0x09bfe31e5c5d5fd74fd7a79dc0dd4dc836459e84490237daa46113e1fbd285de }, -- Art. 118(2^1)
  { art := 11800, para :=  202, textSha := 0xfdfd7a4d52d88ac4b4fdf27bc776d4f8c701699a70e21894d5efda3cff1e2826 }, -- Art. 118(2^2)
  { art := 11800, para :=  203, textSha := 0x2100b5ee7a3f1a1c5a823a45a8345e9788d5062fbf1cee2481ef193705845d38 }, -- Art. 118(2^3)
  { art := 11800, para :=  204, textSha := 0x65dcc74d304f8092bd3d431df4c1e27d898c306d7257e322db7cf010dba127af }, -- Art. 118(2^4)
  { art := 11800, para :=  300, textSha := 0xeecb83edd1727d6b37aff29def8197dc94effb29d31e8f081fb122c1203621b8 }, -- Art. 118(3)
  { art := 11800, para :=  400, textSha := 0x16e472580d8449031fe07b2487cc9bf0595b874d86ba9fb84014671b09b234b0 }, -- Art. 118(4)
  { art := 11800, para :=  500, textSha := 0x5082da2692bbe85eeb5eb08880081fb1ba2b526a8fb92eabcd571211787d15ea }, -- Art. 118(5)
  { art := 11800, para :=  600, textSha := 0x4a62ae55b77df4f7d5b0973a47098700a79440a63cdddf5925ec22546701c8d7 }, -- Art. 118(6)
  { art := 11800, para :=  700, textSha := 0xbbf80927e1109a1f05c58ce5f026b46f31d5b9a56d71c9dfc2139c49b3128238 }, -- Art. 118(7)
  { art := 12100, para :=  100, textSha := 0x1f4bea5bdbfa0acc2c31c461658cf79d048ece73857379b298b1ee2a516a271c }, -- Art. 121(1)
  { art := 12100, para :=  200, textSha := 0xb06de7295b8081ab27f0c1ef04990a012c4211ded8cc9d9dd8c5a29caad9da7d }, -- Art. 121(2)
  { art := 12200, para :=  100, textSha := 0x29b8bd1cceab0130a6fdfab74769cf807cb75c03a7537e81f5a4b0e584984f76 }, -- Art. 122(1)
  { art := 12200, para :=  200, textSha := 0xd4e2b07c25a45ea63d30a4ce309ce7d52462873b3d69d2626d3a994a7e49f90f }, -- Art. 122(2)
  { art := 12200, para :=  300, textSha := 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3 }, -- Art. 122(3)
  { art := 12200, para :=  400, textSha := 0xc7225fa20ad5aab466f53673417d1a7af473c12fc6b794857a4657fa31b806ce }, -- Art. 122(4)
  { art := 12200, para :=  500, textSha := 0x2b85a07c79b004096b683a6d7b3f49fd28b90a79e8aae6cf890132656f0db959 }, -- Art. 122(5)
  { art := 12200, para :=  600, textSha := 0x5a445cd4d312fac09e31c4cce91f650f2be771d1e041bafb4a2f618870bb3f5f }, -- Art. 122(6)
  { art := 12200, para :=  700, textSha := 0xac01527567a303ab61cc33bb8fc5c5359d8bba8c5ff511d49e22c5b96596decc }, -- Art. 122(7)
  { art := 12200, para :=  800, textSha := 0x48a15d6b12c2b4cab7944247a8d3b938d49c9497ed8679cc1c0217f5b11fde80 }, -- Art. 122(8)
  { art := 12200, para :=  900, textSha := 0x145e2f78464ffb5b562a969024723084ab25db3158cd038c8c0f0d373fc32b45 }, -- Art. 122(9)
  { art := 12300, para :=  100, textSha := 0x36d4a0a1371e5aece21a2950781cf2d452cfc9892453330aa50c7bfe47d21568 }, -- Art. 123(1)
  { art := 12300, para :=  102, textSha := 0x2adaca86d8d486316fc4f27b6e0c711286fea11a26eaebfa4a168c107dd2d39c }, -- Art. 123(1^2)
  { art := 12300, para :=  200, textSha := 0xb713928eb84f64f2ebba5dd840f35cf45ac604e83de0f5da67d0d78df92283cc }, -- Art. 123(2)
  { art := 12300, para :=  700, textSha := 0x422256a5a406f1676ef401cad71780955dd1ace5931138526bd2a11c7ae87a52 }, -- Art. 123(7)
  { art := 12300, para :=  800, textSha := 0x518e0c5ed95119825f80dbcb9ece98d0e7072b505713f811724d3d177230a36d }, -- Art. 123(8)
  { art := 12301, para :=  100, textSha := 0xe3c4cf1b807d2857a40817b575d479142bd49bb98f84195c307dfb9207f9b263 }, -- Art. 123^1(1)
  { art := 12301, para :=  200, textSha := 0xcfc1c03d57fd2c6d1ec24730fcc6b590571973ecdb0b5172c912db0420729ad9 }, -- Art. 123^1(2)
  { art := 12301, para :=  300, textSha := 0x1307d05fef599d6080e5b644442965ae1fe8f7d71f6cbdb581e97977f1b68a9b }, -- Art. 123^1(3)
  { art := 12301, para :=  301, textSha := 0xbce76fa104d60dfd68dab1ad3f542a6be576b325bfba74628970f24a8badef6f }, -- Art. 123^1(3^1)
  { art := 12301, para :=  500, textSha := 0x780788e8970df629051f87fbfd31da06abf28aedf44ba845978a51c628ef23ab }, -- Art. 123^1(5)
  { art := 12301, para :=  600, textSha := 0x8503d977c4f8ba47cb89ee8aab2cdf82c745653145fc558e25504e8155e76aa6 }, -- Art. 123^1(6)
  { art := 12301, para :=  700, textSha := 0x8c13a9c329abf0d12edff0fffaa543f9c82f8e6874804cbc2dfee134c7b41069 }, -- Art. 123^1(7)
  { art := 12301, para :=  800, textSha := 0xf602aa835b5848bcd3b32f48c03529a25f29e25f3f4de8b8f68e6272fa72602c }, -- Art. 123^1(8)
  { art := 12301, para :=  900, textSha := 0xc110a6f8646f29373ed8cfa066e9badd23d2c2b3ff3263ba0d5e21e3c7366e6c }, -- Art. 123^1(9)
  { art := 12301, para := 1000, textSha := 0x576ec6be34b873b4aec17dc80428f9d7017a3bf43d7945520b59a511c3166579 }, -- Art. 123^1(10)
  { art := 12400, para :=    0, textSha := 0x321f8c6c4989d9c6cb4380b20ebdaea6b274e7058b9af3d57e1eb4157ca06534 }, -- Art. 124
  { art := 12500, para :=  100, textSha := 0x2d7f763496ecac4533ebfe946257cb50e6944edd2e956cd69ee68177ed36e026 }, -- Art. 125(1)
  { art := 12500, para :=  200, textSha := 0xb9c1243409eae83b7d407a1f2000c91d68fdd731246392d84737e8d35aa7a1e6 }, -- Art. 125(2)
  { art := 12500, para :=  300, textSha := 0xd2010d2d5c5f1a77f9573825b95be772de907a01e252a52219ce5905cf0a5c49 }, -- Art. 125(3)
  { art := 12500, para :=  400, textSha := 0xaac912bb2a8aa4df669a65be9e83bac3f4d92758b962f12ed68ab75664f27f8c }, -- Art. 125(4)
  { art := 12500, para :=  500, textSha := 0x9000e55b65c9f7f59684223c6172eab7da729f361891324b175bdabc3c1703bc }, -- Art. 125(5)
  { art := 12500, para :=  600, textSha := 0xe798b986530a04807e358c27bbb7851b0163ab9808724209d749848febf28e0a }, -- Art. 125(6)
  { art := 12500, para :=  700, textSha := 0xb1559a086b33fc2e8b981960e1a8e7b87aee1f965b2db8a23d2958ea0f8db33a }, -- Art. 125(7)
  { art := 12500, para :=  800, textSha := 0xc1c0a6b4ed605ed7ecd15bc048712fecce3e2da52f195b0025e91153e782946e }, -- Art. 125(8)
  { art := 12500, para :=  900, textSha := 0x1fc8b1b717273495f8bf2063919fb7092918c632225dbf15d7869e3f4eed1e5d }, -- Art. 125(9)
  { art := 12500, para := 1000, textSha := 0xf4e02410c3a8855d930898b9b5763975cd7365113f50fadd1dcebc4edd2e8f43 }, -- Art. 125(10)
  { art := 12600, para :=  100, textSha := 0x7d6e5a8097675dd42c195989ab8b7cf9490ce222a87716e53bb133332f184dc7 }, -- Art. 126(1)
  { art := 12600, para :=  200, textSha := 0xa1b72ca1596196f2eb148e47b062779ecdbf8d84dc9651ff8cea21a76e2f6c10 }, -- Art. 126(2)
  { art := 12800, para :=  100, textSha := 0xdb8c6b83ff9aceff3cceea246aaa49b0176bc2d8a3c9e2006cde9e48460a96e0 }, -- Art. 128(1)
  { art := 12800, para :=  200, textSha := 0x26bdff03203cd488186a805e2b50e2435246c87af95412028d746b898b1cdf46 }, -- Art. 128(2)
  { art := 12800, para :=  300, textSha := 0x9ddaee33b8f6a3598a8a26c6a3daa9f64c1c1b73338a6a718ee30f73a8fddfba }, -- Art. 128(3)
  { art := 12900, para :=  100, textSha := 0xe57140c647dec9d1c7d49c40908a7455ce23cba6ba512685026c4e4fab89d850 }, -- Art. 129(1)
  { art := 12900, para :=  200, textSha := 0x83a834470f7d1b45f4651a74650543a09f682e0350aef1e972e9cb42b0ff0031 }, -- Art. 129(2)
  { art := 12900, para :=  300, textSha := 0x66614389d1038c593ff9956723bb74cb78e630dc218ed18371ed03ef03c67ac1 }, -- Art. 129(3)
  { art := 13000, para :=  100, textSha := 0x34db06a07e79754f85dd5037a9ccc7e0684953fc4f4dcce87916ffe0bb366412 }, -- Art. 130(1)
  { art := 13000, para :=  200, textSha := 0xdec77a87a499f67435b371176e8915ee308d7ab48c5d8ff8e177181477cb0d7d }, -- Art. 130(2)
  { art := 13000, para :=  201, textSha := 0xa8e867782bea0bdac9ec31e4c3553ee53dae195afc45343e65c334a8d855eae5 }, -- Art. 130(2^1)
  { art := 13000, para :=  202, textSha := 0x4a7e931e3f2dc6857066951d9644b97680ecd2047b18f2d6c0686511edb01ccc }, -- Art. 130(2^2)
  { art := 13000, para :=  300, textSha := 0x4dc20cad5874da11b8b4c730d3feae058d387c1e3f55f52b7ed6da50c35e2c4c }, -- Art. 130(3)
  { art := 13000, para :=  301, textSha := 0x0de7005d043fb96522fa9f382b0a8d2b1cc0a47d5a102ec57b73fc237745228c }, -- Art. 130(3^1)
  { art := 13000, para :=  400, textSha := 0xbdbe92a70ee7de68653b7ee22496a9c9a7313be27a064932d4ec0de0589c7241 }, -- Art. 130(4)
  { art := 13100, para :=  100, textSha := 0x48654ab3d73cc6b3bb29deabf4316f337aaf228d4be284948b86469dcba241e8 }, -- Art. 131(1)
  { art := 13100, para :=  200, textSha := 0xa3f7e15428ba5ec7b6f2d957e07652b5aa4ccb892840b80e443564744e9a26e5 }, -- Art. 131(2)
  { art := 13100, para :=  300, textSha := 0xf2c6d6310d73f3ffacfb8355c6604897bd49d263fa7d92322f6efc52ba1b66c8 }, -- Art. 131(3)
  { art := 13100, para :=  400, textSha := 0x7a7a92410f79c6b137411b9dfebb7efad7e21f4aed207907bc72cad39349a013 }, -- Art. 131(4)
  { art := 13100, para :=  600, textSha := 0xd85928b5e1ea51cd9dbd98771292b551d9ae14e06c9ac810ee7bd7ce15be97ef }  -- Art. 131(6)
]

/-- All 88 active Title V (`T06`) nodes covered by `PitSscResidual` (74 core + 14 support across 17 articles). -/
def pitSscResidual_t06_cites : List Cite := [
  -- Support nodes directly governing calculations (14 nodes, 5 articles)
  { art := 13501, para :=  100, textSha := 0x96751257627e02378f72bca770c1d8fe4a5c5e522cff289da9e5d56f03e12a67 }, -- Art. 135^1(1)
  { art := 13501, para :=  200, textSha := 0xe9daea07b63fd0a30c776e86af3877b3c66820dc31a974dd59ea30701d890ca7 }, -- Art. 135^1(2)
  { art := 13501, para :=  300, textSha := 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2 }, -- Art. 135^1(3)
  { art := 13800, para :=    0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138
  { art := 14800, para :=  100, textSha := 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95 }, -- Art. 148(1)
  { art := 14800, para :=  200, textSha := 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee }, -- Art. 148(2)
  { art := 14800, para :=  300, textSha := 0x7e4f2e880837307edde8b618e9fc960d759da8986be92fc08d40747524beccb3 }, -- Art. 148(3)
  { art := 14800, para :=  400, textSha := 0x5e30e03e1e5c4ea0663c4d713ea65e841e00e1bba549046746327b0f82b56cc7 }, -- Art. 148(4)
  { art := 15600, para :=    0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156
  { art := 17000, para :=  100, textSha := 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff }, -- Art. 170(1)
  { art := 17000, para :=  200, textSha := 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b }, -- Art. 170(2)
  { art := 17000, para :=  300, textSha := 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401 }, -- Art. 170(3)
  { art := 17000, para :=  400, textSha := 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2 }, -- Art. 170(4)
  { art := 17000, para :=  500, textSha := 0xf250ffca9fe2b1bdd4269801409907868fd1720aa41d8b307dd3ad9c3e44509b }, -- Art. 170(5)
  -- Core Lane P Title V nodes (74 nodes, 12 articles)
  { art := 13600, para :=    0, textSha := 0xdf6017c4e5a3229c15debbf657975c0f9b0053aeb96851ef997719e595418d49 }, -- Art. 136
  { art := 13700, para :=  100, textSha := 0xe09244d51ed79cb4436dd199747611dfec0f7f55b9fe02ddd61b5042a5b35d4d }, -- Art. 137(1)
  { art := 13700, para :=  200, textSha := 0xfab26534e3426bfebf4828b4d18ca1210619c8cd92c2ec44ff9d186e12e4e56f }, -- Art. 137(2)
  { art := 15000, para :=  100, textSha := 0x95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8 }, -- Art. 150(1)
  { art := 15000, para :=  200, textSha := 0x59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b }, -- Art. 150(2)
  { art := 15100, para :=  100, textSha := 0x88c7d7d8e71abbdfb17a13fb194b51b051c69720223bb7b4d59b32ec0ecf6e58 }, -- Art. 151(1)
  { art := 15100, para :=  200, textSha := 0x78c46a94438dbb33f577add2f3c5c439ab2e3a0151fd37a57dabefd57056dc46 }, -- Art. 151(2)
  { art := 15100, para :=  300, textSha := 0x40056159286662d8f63c4f7cfc9733c7d22dd59fe7bc2eaf7950e615dd7f6431 }, -- Art. 151(3)
  { art := 15100, para :=  400, textSha := 0x632df09b5d9003f29ae7b67a9edf8763a2c0d8b262c614f1ff25e603c1a5cbb2 }, -- Art. 151(4)
  { art := 15100, para :=  500, textSha := 0xc6f6642223bb3be84bb829029348efa8bc06086dfde24838f0cb3759a734fb45 }, -- Art. 151(5)
  { art := 15100, para :=  600, textSha := 0x1f15874582e652926dd4442d32f1a220672185d09ba1d645c01021fe1b238a6b }, -- Art. 151(6)
  { art := 15100, para :=  700, textSha := 0xd5b31585b54a2dbcb565f083ed4fe11207f261acd076241a43037e19c6e859f1 }, -- Art. 151(7)
  { art := 15100, para :=  800, textSha := 0xc045fa32c41ac4676e6dd9c8dea0213d3dbcfe53a3eafd803f5fbd69c2289578 }, -- Art. 151(8)
  { art := 15100, para :=  900, textSha := 0xf6cdc1c7b71dce3074b8946d400870e8c5689384f03bcff43cb6cd9744d5e1de }, -- Art. 151(9)
  { art := 15100, para := 1000, textSha := 0x312e7354ef6dd6831c7e3b953f25067a3cd5b0069344988fc1f7bbff1d704f12 }, -- Art. 151(10)
  { art := 15100, para := 1100, textSha := 0x0801ae39e9b69353dd3a806be2fe3176ab55d26ae0ded7ae4aab49d603152d0c }, -- Art. 151(11)
  { art := 15100, para := 1200, textSha := 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f }, -- Art. 151(12)
  { art := 15100, para := 1300, textSha := 0xdcd640cfb92878368673d0792284e611f1391519424e520a19f700d849b38ad5 }, -- Art. 151(13)
  { art := 15100, para := 1400, textSha := 0x7e22b0824e3a87e33c05b4a4fc278be6daf2c01f217ab1670eae0c3628538e4f }, -- Art. 151(14)
  { art := 15100, para := 1500, textSha := 0x5a22c4229398c6103536f1bedd65d4a202d2f5e9fbf2e6cf1e1eb2a21317b7c6 }, -- Art. 151(15)
  { art := 15100, para := 1600, textSha := 0x23d19205e715451b519ee39a6d30e9bf313beaa4beebec9afbbdcff3187cae9e }, -- Art. 151(16)
  { art := 15300, para :=  100, textSha := 0xf97cc35e50acf9fa42a5eb2827a92ce855c7f08868b04d817aa8e3310b263b05 }, -- Art. 153(1)
  { art := 15300, para :=  200, textSha := 0x4e7cf36ca4703ce8edb249b3c087bb629d3ed28488891e32ba7c38412beac516 }, -- Art. 153(2)
  { art := 17400, para :=  100, textSha := 0xe0f0a160f53bf6c9a8c56b57df7490f20a5fd0d10c9ed7185b6d4a669035be19 }, -- Art. 174(1)
  { art := 17400, para :=  200, textSha := 0x935462cf4a7a6c1cdf2baa3f241afcb9f5100df8fe0b3584f7310fe73033b4da }, -- Art. 174(2)
  { art := 17400, para :=  300, textSha := 0x0bb2ed0c88da14218f7c2407bb1440ff144ffa32d12b274ca85dce33e886b308 }, -- Art. 174(3)
  { art := 17400, para :=  400, textSha := 0x56826f24a055dc3c5c61a43ce17f66a9d2c90170dab4add7975d11bad64a3bcc }, -- Art. 174(4)
  { art := 17400, para :=  500, textSha := 0x1a837621786e29d80b913ec2c549c77c72d70021072d775520ab7472978ce7fd }, -- Art. 174(5)
  { art := 17400, para :=  600, textSha := 0x3d8d5a5ac5a16224d26a25f869533e465b108c82a8a53828e9dabad101ef6770 }, -- Art. 174(6)
  { art := 17400, para :=  700, textSha := 0xc75dec8489ad28b489f8caa4736d51416786b9c278888374b7065a256eca4625 }, -- Art. 174(7)
  { art := 17400, para :=  800, textSha := 0x263bb1cad307df3d334e3a0bd0deaf582e3748beef4dd581347ad1a8e00638d1 }, -- Art. 174(8)
  { art := 17400, para :=  900, textSha := 0x55c8ac040978f6974d3d894c1f4d8bd512a2b3d9bdc6cfad89634e8dddc4e9eb }, -- Art. 174(9)
  { art := 17400, para := 1000, textSha := 0x45f0fee7c2d04ce14a65f0cbc0be2df4d961a698bd3d775112ea24c2e135e728 }, -- Art. 174(10)
  { art := 17400, para := 1100, textSha := 0xbf864b3592f0ff2f8036e4a383cf7f3a89fb72dbedc84b39c02c4bec06c3c951 }, -- Art. 174(11)
  { art := 17400, para := 1200, textSha := 0x4211bcb565d17d419fd1a05caaa2818981d616606877b9c562d9f16cf228e95d }, -- Art. 174(12)
  { art := 17400, para := 1300, textSha := 0x00c6581aa2234b5a026c1a1cd614645ff6666ed1d90f9197ec5e900ed9aae27d }, -- Art. 174(13)
  { art := 17400, para := 1400, textSha := 0x9a6a5b8251e88e7534611a00987bedfec0601fe2ebf8532d420e8cb05ca5738f }, -- Art. 174(14)
  { art := 17400, para := 1500, textSha := 0xc811eac72fc934b81a7b9f37ce2e970409985978a064bab785550d2986b2a7a1 }, -- Art. 174(15)
  { art := 17400, para := 1600, textSha := 0x5236746a12e5b7d64de5feb571065ec551c077d30f23165bd713434525684943 }, -- Art. 174(16)
  { art := 17400, para := 1700, textSha := 0x3b3a9fdce7a55f94e604dfa288a79e63d8be1340ae4d07d48ef8fb9b2b5fe441 }, -- Art. 174(17)
  { art := 17400, para := 1800, textSha := 0x1b9db50b0f07678e3b81b75fb6cf30ac6cd30e9cad60cbfccac04301310763c9 }, -- Art. 174(18)
  { art := 17401, para :=  100, textSha := 0xc591409863badec77d35fc7b40e5fe63029037a5aed89787a93bbb2cffcec8df }, -- Art. 174^1(1)
  { art := 17401, para :=  200, textSha := 0x07841bdc0c8133880be41e160aa82d95e66a91eb13d2d03400cfa0bbe8ed9166 }, -- Art. 174^1(2)
  { art := 17401, para :=  300, textSha := 0x02a00216e415e4917e00b07f5583eebfa8e9058edc9c9131c98145d8435510c5 }, -- Art. 174^1(3)
  { art := 17401, para :=  400, textSha := 0x0864474523e9eb1ffe3afc799c974b2466b2ac3b4125ad5703bf6b744e286076 }, -- Art. 174^1(4)
  { art := 17401, para :=  500, textSha := 0xc2b267fa8f494d7abf3bde235c2aec2804c8a75f72225dfc0e7e82c09b1e17da }, -- Art. 174^1(5)
  { art := 17401, para :=  600, textSha := 0x8b48e60e96f44d64e54664bcdc9ca9f3a2d01072b5a0463eb287a4283f108b9a }, -- Art. 174^1(6)
  { art := 17401, para :=  700, textSha := 0xf6fb6c57cf8debfcb79b2729837939d5bb854dcaca691f20f9e91e42cf961191 }, -- Art. 174^1(7)
  { art := 17401, para :=  800, textSha := 0x4479245468ab4c1483d94b1fd87acaba120e873d2d103e2ba143a02800fef9fe }, -- Art. 174^1(8)
  { art := 17401, para :=  900, textSha := 0x4fb1b79d7c5111cd1fe4db7defc6111bd383b931ad39707a52340d095ffabc54 }, -- Art. 174^1(9)
  { art := 17401, para := 1000, textSha := 0x339804b50b4b1615e40d8482f52d5ba378943a3051fca98bc4721298bb858adc }, -- Art. 174^1(10)
  { art := 17401, para := 1100, textSha := 0x20f80b0098fd27f7e30a0977dc7a5dbb044baa43cc4880944e555088e34d749a }, -- Art. 174^1(11)
  { art := 17401, para := 1200, textSha := 0x8c2729c352b078d248b1b9f97538766931ac85c43d00ce85db4333edac943b20 }, -- Art. 174^1(12)
  { art := 18000, para :=  100, textSha := 0x97e7af120b7df029701f0efd52883a506336842dbb98292c99f0b4a01081eb72 }, -- Art. 180(1)
  { art := 18000, para :=  200, textSha := 0xa4a5616fb5dbb763022f6455b81aa87fbbbf4d90beb63c73a11bd44c88e4fdc0 }, -- Art. 180(2)
  { art := 18000, para :=  300, textSha := 0x897958431c5ff20bf73d10b8795e86e880cbca932dbbededf0ff27dc4ad768c0 }, -- Art. 180(3)
  { art := 18000, para :=  400, textSha := 0x2f81a4e67d7c725d92fbeacc63b7fa55451450ae38aed06869b9f7b2b1ba8a8f }, -- Art. 180(4)
  { art := 18000, para :=  500, textSha := 0xe8dbfad951951adf4e89f9287c57fb2401dd5840d132e14d1b56fca7864ca476 }, -- Art. 180(5)
  { art := 18201, para :=  100, textSha := 0xc7f2726cab9fbb3ba948d364101260efab5463e4fb1d8f1d2ea1916f937130f3 }, -- Art. 182^1(1)
  { art := 18201, para :=  200, textSha := 0x0e911a4a9b8789062ce02b610e7e6317bdc6d08fe26daa72f8002cf507cf0bf3 }, -- Art. 182^1(2)
  { art := 18201, para :=  300, textSha := 0xcc5b926c752b95f1103435b22af21b639a0af25213bd50260cfd05c0e2d1ccce }, -- Art. 182^1(3)
  { art := 18201, para :=  400, textSha := 0xef4598becb4408d1f10d6ce6f38ee5bcc2edf67d6c3f3261109758e20fde1f83 }, -- Art. 182^1(4)
  { art := 21600, para :=  100, textSha := 0xa438c5abdcdf2fa713a8738f22c56488a7fdfd3dca169dedeb5d00a68c87680a }, -- Art. 216(1)
  { art := 21600, para :=  200, textSha := 0xd0e89b398e4444d3371f620395892805a8773c85c7f536fa9dd35d074d63304b }, -- Art. 216(2)
  { art := 21600, para :=  300, textSha := 0xc4add817a70c521b85ac742fb80deca55f91d248d93126d74c0db3732aa93d8f }, -- Art. 216(3)
  { art := 21600, para :=  400, textSha := 0x523560b31024d73604c0fc6e9a7e5819f7bb95580ace9f393b14f983be0778f7 }, -- Art. 216(4)
  { art := 21800, para :=    0, textSha := 0xf536d29b8e0d13713c5df691e24bd4ebbe03a1e0c8ac900898359789fc3da89b }, -- Art. 218
  { art := 22008, para :=  100, textSha := 0xc7910005b7493cf2ee86b03f9ec9bab2d9ea0a4a4c4e8830c8dd03493f20ff6e }, -- Art. 220^8(1)
  { art := 22008, para :=  200, textSha := 0x29e51cc5abfa269821e7fe0b538600ff8d81dd44157f42cefea411650d0f4619 }, -- Art. 220^8(2)
  { art := 22008, para :=  300, textSha := 0x8fe37ca2d112f316405df99b5d5b996bf379d1f5a78f4cad127e43d3ad08ff8c }, -- Art. 220^8(3)
  { art := 22008, para :=  400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }, -- Art. 220^8(4), repealed from 2028-01-01 by OUG 54/2026 Art. 10(1) pct. 6
  { art := 22008, para :=  500, textSha := 0xfd8f21308614d34a8402413bbdc476c74f6edd8bcc8392bc0c05ef84c801e5e0 }, -- Art. 220^8(5)
  { art := 22008, para :=  600, textSha := 0xac19dda5d5d9b8cba34ce8c02d4487c819a35ebfa706d8eb8d6649ca4ba27215 }, -- Art. 220^8(6)
  { art := 22008, para :=  700, textSha := 0x6e61a3e67d1bba0ee03057fec4e80300a08ea03bb8c1c107e1119e501847c831 }  -- Art. 220^8(7)
]

/-- Complete 270-node provenance pin table for `PitSscResidual` (47 Fiscal Code articles). -/
def pitSscResidual_cites : List Cite :=
  pitSscResidual_t05_cites ++ pitSscResidual_t06_cites

/-- Raw HTML SHA-256 digest of `Legea nr. 202/2026` (MO nr. 865 / 2026-10-15, doc 315218). -/
def law202_2026_sha256 : Nat :=
  0x05ac5e90e5d9259a1cf27c6d9da1ec0591c411eba601c3b1409f6d07f19ff2e9

/-- Statutory effective date of `Legea nr. 202/2026` (`Arts. 18 & 20`: 1 January 2027). -/
def law202_2026_effDay : Day := ymd 2027 1 1

/-- Statutory effective income year of `Legea nr. 202/2026` (`Arts. 18 & 20`: 2027). -/
def law202_2026_effYear : Nat := 2027

private def uniqueKeys {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueKeys xs

private def distinctList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => let r := distinctList xs; if r.contains x then r else x :: r

/-- Exact structural counts: 270 active nodes = 182 T05 + 88 T06 across 47 distinct articles (30 T05 + 17 T06). -/
theorem pitSscResidual_cites_count :
    pitSscResidual_cites.length = 270 ∧
    pitSscResidual_t05_cites.length = 182 ∧
    pitSscResidual_t06_cites.length = 88 ∧
    (distinctList (pitSscResidual_t05_cites.map (·.art))).length = 30 ∧
    (distinctList (pitSscResidual_t06_cites.map (·.art))).length = 17 ∧
    (distinctList (pitSscResidual_cites.map (·.art))).length = 47 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 182 T05 cites and 88 T06 cites is live,
    unrepealed, uneliminated, digest-identical to `T05.tree`/`T06.tree`, with unique `(art, para)` keys. -/
theorem pitSscResidual_cites_fresh :
    pitSscResidual_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    pitSscResidual_t06_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T06.tree) = true ∧
    uniqueKeys (pitSscResidual_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Exhaustive mutation test: flipping 1 bit (`^^^ 1`) in ANY of the 270 pinned digests is caught! -/
theorem pitSscResidual_cites_mutation_detected :
    pitSscResidual_t05_cites.all (fun c =>
      !Corpus.citeFresh RoFiscal.Generated.CF.T05.tree { art := c.art, para := c.para, textSha := c.textSha ^^^ 1 }) = true ∧
    pitSscResidual_t06_cites.all (fun c =>
      !Corpus.citeFresh RoFiscal.Generated.CF.T06.tree { art := c.art, para := c.para, textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-- Provenance proof for `Legea nr. 202/2026` against `RoFiscal.Corpus.BatchCProvenance.findBatchCSuppActPin`. -/
theorem law202_2026_provenance_verified :
    (RoFiscal.Corpus.BatchCProvenance.findBatchCSuppActPin "legea_202_2026").map (·.rawSha256) =
      some law202_2026_sha256 := by
  decide +kernel

/-!
## 2. Core Rational Helpers, Statutory Rates & Blocker Identifiers
-/

def applyRateRat (r : Rate) (base : Rat) : Rat := base * r.toRat

/-- Convert whole EUR to exact RON bani using a 4-decimal BNR rate (`ron4 / 10000` RON/EUR = `ron4 / 100` bani/EUR). -/
def eurWholeToBaniRat (eurWhole : Nat) (rate : BnrRate) : Rat :=
  ((eurWhole * rate.ron4 : Nat) : Rat) / 100

/-- Statutory effective date of `OUG nr. 8/2026 Art. 10(7),(10)` (`Art. 68(5)(g^2,s)`): 1 March 2026. -/
def oug8_2026_effDay : Day := ymd 2026 3 1

/-- Statutory effective date of `Art. 182^1` (`Legea nr. 141/2025 Art. II pct. 38`): 1 August 2025. -/
def art182s1_effDay : Day := ymd 2025 8 1

/-- Nominal statutory 25th-of-next-month remittance date (Arts. 68^1(4), 68^2(4), 72(5), 84(9), 84^1(6), 96^2). -/
def evalDue25NextMonth (y : Int) (m : Nat) : Verdict Day :=
  if m < 1 || 12 < m then .blocked (.outOfScope Art78_82.scopeIdArt78InvalidMonth)
  else if m == 12 then .value (ymd (y + 1) 1 25)
  else .value (ymd y (m + 1) 25)

theorem due25NextMonth_calendar_bounds :
    evalDue25NextMonth 2026 0 = .blocked (.outOfScope Art78_82.scopeIdArt78InvalidMonth) ∧
    evalDue25NextMonth 2026 1 = .value (ymd 2026 2 25) ∧
    evalDue25NextMonth 2026 11 = .value (ymd 2026 12 25) ∧
    evalDue25NextMonth 2026 12 = .value (ymd 2027 1 25) ∧
    evalDue25NextMonth 2026 13 = .blocked (.outOfScope Art78_82.scopeIdArt78InvalidMonth) ∧
    evalDue25NextMonth 2026 123 = .blocked (.outOfScope Art78_82.scopeIdArt78InvalidMonth) := by
  decide +kernel

/-- Art. 122(3): Statutory D212 filing & payment deadline: 25 May inclusive of `incomeYear + 1`. -/
def d212DeadlineDay (incomeYear : Nat) : Day :=
  ymd ((incomeYear + 1 : Nat) : Int) 5 25

def pitStandardRate : Rate := { num := 10, den := 100, den_pos := by omega }
def gamblingTier2Rate : Rate := { num := 20, den := 100, den_pos := by omega }
def gamblingTier3Rate : Rate := { num := 40, den := 100, den_pos := by omega }
def realEstateOver3YrRate : Rate := { num := 1, den := 100, den_pos := by omega }
def realEstateUpTo3YrRate : Rate := { num := 3, den := 100, den_pos := by omega }
def scholarshipCapRate : Rate := { num := 5, den := 100, den_pos := by omega }
def protocolCapRate : Rate := { num := 2, den := 100, den_pos := by omega }
def socialExpenseCapRate : Rate := { num := 5, den := 100, den_pos := by omega }
def profOrgCapRate : Rate := { num := 5, den := 100, den_pos := by omega }
def vehicleMixedCapRate : Rate := { num := 50, den := 100, den_pos := by omega }
def shortTermAccommDeductionRate : Rate := { num := 30, den := 100, den_pos := by omega }
def ipFlatDeductionRate : Rate := { num := 40, den := 100, den_pos := by omega }
def evalRentalFlatDeductionRate : Rate := { num := 20, den := 100, den_pos := by omega }
def casRate : Rate := { num := 25, den := 100, den_pos := by omega }
def cassRate : Rate := { num := 10, den := 100, den_pos := by omega }
def dependantCassTranche1Rate : Rate := { num := 25, den := 100, den_pos := by omega }
def dependantCassTranche2Rate : Rate := { num := 75, den := 100, den_pos := by omega }
def ceiDEmployerCeilingRate : Rate := { num := 33, den := 100, den_pos := by omega }

-- Blocker IDs keyed to statutory designations.
namespace BlockId
def unresolvedArt68_5_nFxInterest : Nat := 680514
def outOfScopeArt63_2NonNotaryLawyer : Nat := 6302
def outOfScopeArt68s3OperatorInArt85 : Nat := 6803
def outOfScopeArt85Over30Days : Nat := 8303
def conflictArt59DepartureBeforeArrival : Nat := 5904
def conflictArt65DeathOutsideYear : Nat := 6502
def conflictArt68EtfSettlementBeforePayment : Nat := 6805
def conflictArt69EmptyActivities : Nat := 6906
def conflictArt69NormBelow12MinimumWage : Nat := 6903
def conflictArt69ZeroYearDays : Nat := 6905
def conflictArt69s1InvalidRevertYear : Nat := 6901
def conflictArt69s1MissingTimelyD212 : Nat := 69012
def conflictArt110UnknownGamblingKind : Nat := 11004
def conflictArt116InvalidAnrpClaim : Nat := 116032
def conflictArt121RateOver10Pct : Nat := 12101
def conflictArt122InvalidDays : Nat := 12205
def conflictArt123s1InvalidParams : Nat := 12301
def conflictArt124InvalidShareOrOwners : Nat := 12400
def conflictArt125InvalidShare : Nat := 12505
def conflictArt130InvalidMonths : Nat := 130021
def conflictArt131DuplicateCountryKind : Nat := 13104
def conflictArt131UnboundProof : Nat := 13101
def conflictArt148ChosenBelowFloor : Nat := 14802
def conflictArt148OptInBelow12MinimumWage : Nat := 14804
def conflictArt151InvalidMonths : Nat := 15103
def conflictArt151ChosenBelowMidYearFloor : Nat := 151031
def conflictArt182s1IneligibleOrZeroDep : Nat := 18201
def conflictCeiEarlyWithdrawal : Nat := 2020503
def conflictCeiSEmployerContribution : Nat := 202031
def conflictCeiMissingEligibility : Nat := 2020502
def conflictCeiMissingEmployerRule : Nat := 2021904
def conflictCeiMissingPriorEmployerProof : Nat := 2021907
end BlockId

/-!
## 3. Title IV General Rules (`Arts. 59, 62, 63, 64, 65`)
-/

/-- How a non-resident satisfies residency under `Art. 7 pct. 28 lit. b) / c)` (`Art. 59(2), (2^1), (3)`). -/
inductive ResidencyTrigger where
  | vitalInterests (declaredDay : Day)
  | presence183 (arrivalDay : Day)
deriving DecidableEq, Repr

/-- `Art. 59(2), (2^1), (3)`: First day of worldwide taxation. The DTT exception of `(3)` applies ONLY to `(2)`. -/
def evalArt59WorldwideStart (t : ResidencyTrigger) (provesTreatyResidenceAbroad : Bool) : Option Day :=
  match t with
  | .vitalInterests d => if provesTreatyResidenceAbroad then none else some d
  | .presence183 d => some d

/-- `Art. 59(4), (5), (7)`: Departure notification form (`Art. 230(7)`) is due 30 days before departure
    ONLY when planned absence exceeds 183 days in any consecutive 12-month interval (`183 < plannedAbsenceDaysIn12m`). -/
def evalArt59DepartureFormDue (departureDay : Day) (plannedAbsenceDaysIn12m : Nat) : Option Day :=
  if 183 < plannedAbsenceDaysIn12m then some (departureDay - 30) else none

/-- Taxpayer residence / nexus category under `Art. 59(1)-(7)` (including `Art. 59(4)` departure end-date). -/
inductive TaxResidenceStatus where
  | roDomiciled
  | foreignResidentVitalInterests (firstDay : Day) (departureDay : Option Day) (hasTreatyResidenceCert : Bool)
  | foreignResidentOver183Days (arrivalDay : Day) (departureDay : Option Day)
  | roDomiciledMovedToTreatyState (changeDay : Day) (hasForeignResidenceCert : Bool)
  | roDomiciledMovedToNonTreatyState (changeYear : Nat)
  | nonResidentPfaViaPermanentEstablishment
  | nonResidentDependentInRO
  | nonResidentOtherRoSource
deriving DecidableEq, Repr

/-- Territorial scope outcome under `Art. 59`. -/
inductive PitScopeStatus where
  | worldwide
  | roSourceOnly
  | permanentEstablishmentAttributableNetOnly
  | roDependentNetOnly
  | treatyGoverns
deriving DecidableEq, Repr

/-- Input facts for `Art. 59` PIT territorial scope evaluation (evaluation year derived strictly from `evalDay`). -/
structure Art59Facts where
  status : TaxResidenceStatus
  evalDay : Day
deriving DecidableEq, Repr

/-- `Art. 59(1)-(7)`: Determine PIT territorial scope (3-year non-DTT tail derived from `evalDay`,
    DTT cert proof, arrival-day start, and `Art. 59(4)` departure end-date). -/
def evalArt59PitScopeOnCoveredDay (f : Art59Facts) : Verdict PitScopeStatus :=
  match f.status with
  | .roDomiciled => .value .worldwide
  | .foreignResidentVitalInterests firstDay depOpt hasDttCert =>
      match depOpt with
      | some dep =>
          if dep < firstDay then
            .blocked (.conflict BlockId.conflictArt59DepartureBeforeArrival 5904)
          else if hasDttCert then .value .treatyGoverns
          else if firstDay ≤ f.evalDay && f.evalDay ≤ dep then .value .worldwide
          else .value .roSourceOnly
      | none =>
          if hasDttCert then .value .treatyGoverns
          else if firstDay ≤ f.evalDay then .value .worldwide
          else .value .roSourceOnly
  | .foreignResidentOver183Days arrivalDay depOpt =>
      match depOpt with
      | some dep =>
          if dep < arrivalDay then
            .blocked (.conflict BlockId.conflictArt59DepartureBeforeArrival 5904)
          else if arrivalDay ≤ f.evalDay && f.evalDay ≤ dep then .value .worldwide
          else .value .roSourceOnly
      | none =>
          if arrivalDay ≤ f.evalDay then .value .worldwide
          else .value .roSourceOnly
  | .roDomiciledMovedToTreatyState changeDay hasForeignCert =>
      if f.evalDay < changeDay then .value .worldwide
      else if hasForeignCert then .value .roSourceOnly
      else .value .worldwide
  | .roDomiciledMovedToNonTreatyState changeYear =>
      let tailEndDay : Day := ymd ((changeYear + 3 : Nat) : Int) 12 31
      if f.evalDay ≤ tailEndDay then .value .worldwide
      else .value .roSourceOnly
  | .nonResidentPfaViaPermanentEstablishment => .value .permanentEstablishmentAttributableNetOnly
  | .nonResidentDependentInRO => .value .roDependentNetOnly
  | .nonResidentOtherRoSource => .value .roSourceOnly

/-- Public rule of `evalArt59PitScopeOnCoveredDay`. When the evaluated day is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt59PitScope (f : Art59Facts) : Verdict PitScopeStatus :=
  if f.evalDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt59PitScopeOnCoveredDay f

/-- **Div 1 Resolution (`Art. 62`)**: Complete **29-letter** verbatim non-taxable catalogue
    (`a`–`z`, including `o^1`, `ș` [`litS1`], and `ț` [`litT1`]). -/
inductive Art62Letter where
  | litA  | litB  | litC  | litD  | litE  | litF  | litG  | litH  | litI  | litJ
  | litK  | litL  | litM  | litN  | litO  | litO1 | litP  | litQ  | litR  | litS
  | litS1 | litT  | litT1 | litU  | litV  | litW  | litX  | litY  | litZ
deriving DecidableEq, Repr

/-- Explicit enumeration of all 29 verbatim letters of `Art. 62`. -/
def allArt62Letters : List Art62Letter := [
  .litA, .litB, .litC, .litD, .litE, .litF, .litG, .litH, .litI, .litJ,
  .litK, .litL, .litM, .litN, .litO, .litO1, .litP, .litQ, .litR, .litS,
  .litS1, .litT, .litT1, .litU, .litV, .litW, .litX, .litY, .litZ
]

/-- All 9 verbatim statutory conditions governing conditional letters of `Art. 62` (`b, f, g, k, m, p, q, s, t`). -/
structure Art62QualificationFacts where
  letter : Art62Letter
  recipientEarnsSalary : Bool                    -- lit. b)
  isFerrousOrNonFerrousMetalScrap : Bool         -- lit. f)
  isInsuranceAmortizationDrawGain : Bool         -- lit. g)
  isSpecialCategoryPension : Bool                -- lit. k): war invalids, missions, service invalidity
  isContributoryPrivateOrBudgetPension : Bool    -- lit. k): taxable pensions excluded from lit. k)
  isSecuritiesGoldOrRealEstateTransfer : Bool    -- lit. m): Cap. V and Cap. IX excluded
  isRealEstateInheritanceOrDonation : Bool       -- lit. p): governed by Art. 111(2)-(3)
  hasReciprocity : Bool                          -- lit. q), t)
  hasMaeConfirmation : Bool                      -- lit. s), t)
deriving DecidableEq, Repr

/-- **Div 1 Resolution (`Art. 62`)**: Verbatim non-taxability evaluation across all 29 letters and 9 conditions. -/
def isArt62NonTaxable (f : Art62QualificationFacts) : Bool :=
  match f.letter with
  | .litB => !f.recipientEarnsSalary
  | .litF => !f.isFerrousOrNonFerrousMetalScrap
  | .litG => !f.isInsuranceAmortizationDrawGain
  | .litK => f.isSpecialCategoryPension || !f.isContributoryPrivateOrBudgetPension
  | .litM => !f.isSecuritiesGoldOrRealEstateTransfer
  | .litP => !f.isRealEstateInheritanceOrDonation
  | .litQ => f.hasReciprocity
  | .litS => f.hasMaeConfirmation
  | .litT => f.hasReciprocity && f.hasMaeConfirmation
  | _ => true

/-- `Art. 63` fiducie event classification. -/
inductive FiducieEvent where
  | transferConstituentToFiduciary (bothTitleIVTaxpayers : Bool)
  | fiduciaryRemuneration (isNotaryOrLawyer : Bool)
  | trustAdministration (constituentIsTitleIVTaxpayer : Bool)
  | transferFiduciaryToBeneficiary (beneficiaryIsConstituent : Bool) (appraisedValueBani : Nat)
deriving DecidableEq, Repr

/-- `Art. 63` fiducie statutory tax classification. -/
inductive FiducieRegime where
  | notTaxable
  | adjacentIndependentIncomeCapII
  | ownCategoryRules
  | otherSourcesCapX (taxableBaseExactBani : Rat) (pit10ExactBani : Rat)
deriving DecidableEq, Repr

/-- `Art. 63` outcome record. -/
structure Art63Result where
  regime : FiducieRegime
  lossesDefinitiveAndNonDeductible : Bool
  fiduciaryFulfillsConstituentObligations : Bool
deriving DecidableEq, Repr

/-- **Div 2 Resolution (`Art. 63(1)-(4)`)**: Non-notary/lawyer fiduciaries block `.outOfScope 6302`;
    administration income routes to `.ownCategoryRules` (never hardcoded 10%); transfer to third-party
    beneficiary is taxed at 10% under Cap. X; constituent and fiduciary losses are definitive/non-deductible. -/
def evalArt63Fiducie (ev : FiducieEvent) : Verdict Art63Result :=
  match ev with
  | .transferConstituentToFiduciary true =>
      .value { regime := .notTaxable, lossesDefinitiveAndNonDeductible := false, fiduciaryFulfillsConstituentObligations := false }
  | .transferConstituentToFiduciary false =>
      .blocked (.outOfScope BlockId.outOfScopeArt63_2NonNotaryLawyer)
  | .fiduciaryRemuneration true =>
      .value { regime := .adjacentIndependentIncomeCapII, lossesDefinitiveAndNonDeductible := false, fiduciaryFulfillsConstituentObligations := false }
  | .fiduciaryRemuneration false =>
      .blocked (.outOfScope BlockId.outOfScopeArt63_2NonNotaryLawyer)
  | .trustAdministration constituentIsTitleIV =>
      .value { regime := .ownCategoryRules, lossesDefinitiveAndNonDeductible := true, fiduciaryFulfillsConstituentObligations := constituentIsTitleIV }
  | .transferFiduciaryToBeneficiary true _ =>
      .value { regime := .notTaxable, lossesDefinitiveAndNonDeductible := true, fiduciaryFulfillsConstituentObligations := false }
  | .transferFiduciaryToBeneficiary false appraised =>
      let base : Rat := (appraised : Rat)
      .value {
        regime := .otherSourcesCapX base (applyRateRat pitStandardRate base)
        lossesDefinitiveAndNonDeductible := true
        fiduciaryFulfillsConstituentObligations := false
      }

/-- `Art. 64(1)`: Standard 10% PIT on nonnegative taxable base. -/
def art64StandardPit (taxableBaseExactBani : Rat) : Rat :=
  applyRateRat pitStandardRate (RatUtil.clampNonneg taxableBaseExactBani)

/-- `Art. 65(1)-(2)`: Tax period boundaries (shortened upon taxpayer death during the fiscal year). -/
structure Art65PeriodResult where
  startDay : Day
  endDayIncl : Day
  isShortenedByDeath : Bool
deriving DecidableEq, Repr

/-- `Art. 65(1)-(2)`: Calendar year, or `Jan 1 .. deathDay` when death occurs inside `taxYear`. -/
def evalArt65TaxPeriodOnCoveredYear (taxYear : Nat) (deathDay : Option Day) : Verdict Art65PeriodResult :=
  let jan1 := ymd (taxYear : Int) 1 1
  let dec31 := ymd (taxYear : Int) 12 31
  match deathDay with
  | none =>
      .value { startDay := jan1, endDayIncl := dec31, isShortenedByDeath := false }
  | some dd =>
      if dd < jan1 || dec31 < dd then
        .blocked (.conflict BlockId.conflictArt65DeathOutsideYear 6501)
      else
        .value { startDay := jan1, endDayIncl := dd, isShortenedByDeath := true }

/-- Public rule of `evalArt65TaxPeriodOnCoveredYear`. When the tax year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt65TaxPeriod (taxYear : Nat) (deathDay : Option Day) : Verdict Art65PeriodResult :=
  if taxYear < firstCoveredIncomeYear then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt65TaxPeriodOnCoveredYear taxYear deathDay

/-!
## 4. Title IV Independent Activities Residual (`Arts. 68, 68^1, 68^2, 68^3, 69, 69^1, 69^2`)
-/

/-- Vehicle classification under `Art. 68(5)(j)` (1-car-per-person cap on ordinary passenger cars)
    and `Art. 68(7)(k)` (100% exclusive/special-purpose vs 50% mixed use). -/
inductive Art68VehicleUse where
  | ordinaryCarExclusiveBusiness  -- Subject to Art. 68(5)(j) 1-car-per-person cap; 100% deductible if selected
  | ordinaryCarMixedUse           -- Subject to Art. 68(5)(j) 1-car-per-person cap; 50% deductible if selected
  | specialPurposeOrNonCarExempt  -- Outside Art. 68(5)(j) passenger-car cap (Art. 68(7)(k) pct. 1-5, >3.5t, >9 seats): 100% deductible
deriving DecidableEq, Repr

/-- Individual vehicle running-cost item under `Art. 68(5)(j)` & `(7)(k)`. -/
structure Art68VehicleExpense where
  runningCostsBani : Nat
  useKind : Art68VehicleUse
deriving DecidableEq, Repr

/-- `Art. 68(5)(j)` & `(7)(k)`: Special-purpose/exempt vehicles (outside the passenger-car cap) deduct 100%;
    ordinary passenger cars (`ordinaryCarExclusiveBusiness` at 100%, `ordinaryCarMixedUse` at 50%) are capped
    to AT MOST ONE ordinary car per person (selecting the single ordinary car yielding the highest deduction). -/
def evalArt68VehicleDeduction (vehicles : List Art68VehicleExpense) : Rat :=
  let specialExemptSum : Rat :=
    vehicles.foldl (fun acc v =>
      match v.useKind with
      | .specialPurposeOrNonCarExempt => acc + (v.runningCostsBani : Rat)
      | _ => acc) 0
  let bestOrdinarySingleCar : Rat :=
    vehicles.foldl (fun acc v =>
      let candidate : Rat :=
        match v.useKind with
        | .ordinaryCarExclusiveBusiness => (v.runningCostsBani : Rat)
        | .ordinaryCarMixedUse => applyRateRat vehicleMixedCapRate (v.runningCostsBani : Rat)
        | .specialPurposeOrNonCarExempt => 0
      RatUtil.maxRat acc candidate) 0
  specialExemptSum + bestOrdinarySingleCar

/-- Holder eligibility facts required under `Legea 202/2026 Art. 5(2)` before deducting CEI-D contributions. -/
structure CeiHolderEligibility where
  holderAgeYears : Nat
  hasOpenedPensionRights : Bool
deriving DecidableEq, Repr

/-- Input facts for **Div 3 Resolution (`Art. 68(1), (4)(b), (4^3), (5), (6), (7)`)**. -/
structure Art68RealFacts where
  incomeYear : Nat
  grossIncomeBani : Nat
  ordinaryDeductibleBani : Nat                 -- Art. 68(4), (4^1), (4^2)
  privateScholarshipsBani : Nat                -- Art. 68(5)(a): <= 5% of Art. 68(6) base
  protocolExpensesBani : Nat                   -- Art. 68(5)(b): <= 2% of Art. 68(6) base
  staffSalariesBani : Nat
  socialExpensesBani : Nat                     -- Art. 68(5)(c): <= 5% of staff salaries
  voluntaryPensionBani : Nat                   -- Art. 68(5)(g): <= EUR 400/yr
  occupationalPensionBani : Nat                -- Art. 68(5)(g^1): <= EUR 400/yr, paid >= 2026-03-01 in incomeYear
  occupationalPensionPaymentDay : Option Day   -- OUG 8/2026 Art. 10(6),(10) & Art. 68(4)(b)
  peppContributionBani : Nat                   -- Art. 68(5)(g^2): <= EUR 400/yr, paid >= 2026-03-01 in incomeYear
  peppPaymentDay : Option Day                  -- OUG 8/2026 Art. 10(6),(10) & Art. 68(4)(b)
  voluntaryHealthBani : Nat                    -- Art. 68(5)(h): <= EUR 400/yr
  profAssocDuesBani : Nat                      -- Art. 68(5)(p): <= EUR 4,000/yr
  mandatoryProfOrgBani : Nat                   -- Art. 68(5)(q): <= 5% of gross
  sportSubscriptionBani : Nat                  -- Art. 68(5)(r): <= EUR 100/yr (CAEN 9311-9313)
  personalEtfAcqBani : Nat                     -- Art. 68(5)(s): <= EUR 400/yr, paid & settled >= 2026-03-01, allocated to payment year
  etfTransactionFeesBani : Nat                 -- Art. 68(5)(s): transaction fees excluded from deduction
  etfPaymentDay : Option Day                   -- OUG 8/2026 Art. 10(7) & Art. 68(4)(b): paid >= 2026-03-01 in incomeYear
  etfSettlementDay : Option Day                -- OUG 8/2026 Art. 10(7) & Art. 68(5)(s): settled >= 2026-03-01 and >= etfPaymentDay
  etfHasArt96_sup1_IntermediaryProof : Bool        -- Art. 68(5)(s): Art. 96^1(1) intermediary justifying doc
  vehicles : List Art68VehicleExpense          -- Art. 68(5)(j) & (7)(k): max 1 ordinary car per person
  ronNonBankInterestBani : Nat                 -- Art. 68(5)(n): capped at BNR reference rate
  ronNonBankBnrCapBani : Nat
  hasFxNonBankInterest : Bool                  -- Art. 68(5)(n): points to repealed Art. 27(7)(b)
  ceiDContributionsBani : Nat                  -- Art. 68(4^3) added by Legea 202/2026 (gated >= 2027)
  ceiDEligibility : Option CeiHolderEligibility -- Legea 202/2026 Art. 5(2): age < 65 & no pension
  bnrRateEur : Option BnrRate                  -- Required whenever any eligible EUR cap item > 0
deriving Repr

/-- Output of `Art. 68` real-system independent-activity computation. -/
structure Art68RealResult where
  otherDeductibleExactBani : Rat
  art68_6CalcBaseExactBani : Rat
  deductibleScholarshipsExactBani : Rat
  deductibleProtocolExactBani : Rat
  deductibleSocialExactBani : Rat
  deductibleEurCappedTotalExactBani : Rat
  deductibleVoluntaryPensionExactBani : Rat
  deductibleProfAssocDuesExactBani : Rat
  deductibleMandatoryProfOrgExactBani : Rat
  deductibleVehicleExactBani : Rat
  deductibleRonInterestExactBani : Rat
  deductibleCeiDExactBani : Rat
  totalDeductibleExactBani : Rat
  netIncomeExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 3 Resolution (`Art. 68(1), (4)(b), (4^3), (5), (6), (7)`)**:
    Computes `art68_6CalcBaseExactBani = gross - ALL other deductible expenses` (verbatim `Art. 68(6)`),
    enforces `OUG 8/2026 Art. 10(6),(7),(10)` `≥ 2026-03-01` date gates AND `Art. 68(4)(b)` payment-year
    cash-basis matching for occupational pension (`g^1`), PEPP (`g^2`), and ETF (`s`, requiring BOTH payment
    and settlement dates, `Art. 96^1` intermediary proof, and fee exclusion), enforces the `Art. 68(5)(j)`
    1-ordinary-car-per-person cap alongside `Art. 68(7)(k)` fractions, enforces `Legea 202/2026 Art. 5(2)`
    eligibility for CEI-D (`≥ 2027`, age `< 65`, no pension), blocks FX non-bank interest with
    `.unresolvedRef 680514`, and requires `bnrRateEur` for eligible EUR items. -/
def evalArt68RealSystemOnCoveredYear (f : Art68RealFacts) : Verdict Art68RealResult :=
  if f.hasFxNonBankInterest then
    .blocked (.unresolvedRef BlockId.unresolvedArt68_5_nFxInterest)
  else if 0 < f.ceiDContributionsBani && f.incomeYear < law202_2026_effYear then
    .blocked (.outOfScope BlockId.outOfScopeCeiBeforeStart)
  else
    let incYearInt : Int := (f.incomeYear : Int)
    let ceiDVerdict : Verdict Rat :=
      if f.ceiDContributionsBani == 0 then .value 0
      else match f.ceiDEligibility with
        | none => .blocked (.conflict BlockId.conflictCeiMissingEligibility 2020502)
        | some elig =>
            if elig.hasOpenedPensionRights || 65 ≤ elig.holderAgeYears then .value 0
            else .value (f.ceiDContributionsBani : Rat)
    Core.Verdict.bind ceiDVerdict fun dCeiD =>
      let occVerdict : Verdict Nat :=
        if f.occupationalPensionBani == 0 || f.incomeYear < 2026 then .value 0 -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 27, Art. 10(6) (Art. 68(5))
        else match f.occupationalPensionPaymentDay with
          | none => .blocked (.missing [.inputFact "f_occupational_pension_payment_date" []])
          | some pd =>
              if pd < oug8_2026_effDay || (Core.dayToYmd pd).1 != incYearInt then .value 0
              else .value f.occupationalPensionBani
      Core.Verdict.bind occVerdict fun eligOcc =>
        let peppVerdict : Verdict Nat :=
          if f.peppContributionBani == 0 || f.incomeYear < 2026 then .value 0 -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 27, Art. 10(6) (Art. 68(5))
          else match f.peppPaymentDay with
            | none => .blocked (.missing [.inputFact "f_pepp_payment_date" []])
            | some pd =>
                if pd < oug8_2026_effDay || (Core.dayToYmd pd).1 != incYearInt then .value 0
                else .value f.peppContributionBani
        Core.Verdict.bind peppVerdict fun eligPepp =>
          let etfVerdict : Verdict Nat :=
            if f.personalEtfAcqBani == 0 || f.incomeYear < 2026 || !f.etfHasArt96_sup1_IntermediaryProof then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 28, Art. 10(7) (Art. 68(5))
              .value 0
            else match f.etfPaymentDay, f.etfSettlementDay with
              | none, _ | _, none =>
                  .blocked (.missing (
                    (if f.etfPaymentDay.isNone then [.inputFact "f_etf_payment_date" []] else []) ++
                    (if f.etfSettlementDay.isNone then [.inputFact "f_etf_settlement_date" []] else [])))
              | some pd, some sd =>
                  if sd < pd then
                    .blocked (.conflict BlockId.conflictArt68EtfSettlementBeforePayment 6805)
                  else if pd < oug8_2026_effDay || sd < oug8_2026_effDay ||
                     (Core.dayToYmd pd).1 != incYearInt then
                    .value 0
                  else
                    .value (f.personalEtfAcqBani - f.etfTransactionFeesBani)
          Core.Verdict.bind etfVerdict fun eligEtf =>
            let needsEurRate : Bool :=
              f.voluntaryPensionBani > 0 || eligOcc > 0 ||
              eligPepp > 0 || f.voluntaryHealthBani > 0 ||
              f.profAssocDuesBani > 0 || f.sportSubscriptionBani > 0 ||
              eligEtf > 0
            let eurDedVerdict : Verdict (Rat × Rat × Rat) :=
              match f.bnrRateEur with
              | none =>
                  if needsEurRate then .blocked (.missing [.inputFact "f_bnr_rate_eur" []]) else .value (0, 0, 0)
              | some r =>
                  let cap400 := eurWholeToBaniRat 400 r
                  let cap100 := eurWholeToBaniRat 100 r
                  let cap4000 := eurWholeToBaniRat 4000 r
                  let pension := RatUtil.minRat (f.voluntaryPensionBani : Rat) cap400
                  let dues := RatUtil.minRat (f.profAssocDuesBani : Rat) cap4000
                  .value (
                    pension +
                    RatUtil.minRat (eligOcc : Rat) cap400 +
                    RatUtil.minRat (eligPepp : Rat) cap400 +
                    RatUtil.minRat (f.voluntaryHealthBani : Rat) cap400 +
                    dues +
                    RatUtil.minRat (f.sportSubscriptionBani : Rat) cap100 +
                    RatUtil.minRat (eligEtf : Rat) cap400, pension, dues)
            Core.Verdict.bind eurDedVerdict fun (dEur, dPension, dDues) =>
              let gross : Rat := (f.grossIncomeBani : Rat)
              let dSocial := RatUtil.minRat (f.socialExpensesBani : Rat) (applyRateRat socialExpenseCapRate (f.staffSalariesBani : Rat))
              let dProfOrg := RatUtil.minRat (f.mandatoryProfOrgBani : Rat) (applyRateRat profOrgCapRate gross)
              let dVeh := evalArt68VehicleDeduction f.vehicles
              let dRonInt := RatUtil.minRat (f.ronNonBankInterestBani : Rat) (f.ronNonBankBnrCapBani : Rat)
              let otherDed : Rat :=
                (f.ordinaryDeductibleBani : Rat) + dSocial + dEur + dProfOrg + dVeh + dRonInt + dCeiD
              let rawBase : Rat := gross - otherDed
              let posBase : Rat := RatUtil.clampNonneg rawBase
              let dSchol := RatUtil.minRat (f.privateScholarshipsBani : Rat) (applyRateRat scholarshipCapRate posBase)
              let dProto := RatUtil.minRat (f.protocolExpensesBani : Rat) (applyRateRat protocolCapRate posBase)
              let totDed := otherDed + dSchol + dProto
              .value {
                otherDeductibleExactBani := otherDed
                art68_6CalcBaseExactBani := rawBase
                deductibleScholarshipsExactBani := dSchol
                deductibleProtocolExactBani := dProto
                deductibleSocialExactBani := dSocial
                deductibleEurCappedTotalExactBani := dEur
                deductibleVoluntaryPensionExactBani := dPension
                deductibleProfAssocDuesExactBani := dDues
                deductibleMandatoryProfOrgExactBani := dProfOrg
                deductibleVehicleExactBani := dVeh
                deductibleRonInterestExactBani := dRonInt
                deductibleCeiDExactBani := dCeiD
                totalDeductibleExactBani := totDed
                netIncomeExactBani := gross - totDed
              }

/-- Public rule of `evalArt68RealSystemOnCoveredYear`. When the income year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt68RealSystem (f : Art68RealFacts) : Verdict Art68RealResult :=
  if f.incomeYear < firstCoveredIncomeYear then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt68RealSystemOnCoveredYear f

/-- Input facts for `Art. 68^1` + `Art. 153(2)` + `Art. 174(5)` sports contract withholding (**Div 5**). -/
structure Art68s1SportsFacts where
  incomeYear : Nat
  grossPaymentBani : Nat
  ytdSportsCassBaseBeforeBani : Nat
  jan1MinimumWageBani : Option Nat
  payerHasBookkeepingObligation : Bool
  payeeIsAssociationOrBookkeepingEntity : Bool
  cassApplicable : Bool                  -- Art. 153(2): false when valid foreign health coverage excludes CASS
deriving DecidableEq, Repr

/-- Output of `Art. 68^1` + `Art. 174(5)` sports contract withholding. -/
structure Art68s1SportsResult where
  withholdingApplies : Bool
  cassBaseThisPaymentExactBani : Rat
  cassWithheldExactBani : Rat
  pitBaseExactBani : Rat
  finalPitWithheldExactBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- **Div 5 & Div 11 Resolution (`Art. 68^1(1)-(6)` + `Art. 153(2)` + `Art. 174(5)` + `Art. 220^8(7)`)**:
    Blocks a year before 2025 as before coverage. The cap of `Art. 174(5)` is
    `ceilingInMinimumWages` wages of 1 January: 60 for income of 2025
    (`fiscal_code_dated_articles.json`) and 72 from 2026 (`Legea 239/2025 Art. XII pct. 20`). Respects
    `cassApplicable` (foreign coverage yields 0 CASS so PIT is 10% of full gross), caps cumulative
    sports CASS base at `72 MW`, deducts withheld CASS from PIT base, and applies 10% final PIT. -/
def evalArt68s1SportsAtJanuaryWage (jan1MinimumWageBani ceilingInMinimumWages : Nat)
    (f : Art68s1SportsFacts) : Verdict Art68s1SportsResult :=
  if !f.payerHasBookkeepingObligation || f.payeeIsAssociationOrBookkeepingEntity then
    .value {
      withholdingApplies := false, cassBaseThisPaymentExactBani := 0, cassWithheldExactBani := 0
      pitBaseExactBani := 0, finalPitWithheldExactBani := 0, remittanceDayOfNextMonth := 0
    }
  else if f.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let cassBase : Rat :=
      if !f.cassApplicable then 0
      else
        let annualCap : Rat := ((ceilingInMinimumWages * jan1MinimumWageBani : Nat) : Rat)
        let remCap : Rat := RatUtil.clampNonneg (annualCap - (f.ytdSportsCassBaseBeforeBani : Rat))
        RatUtil.minRat (f.grossPaymentBani : Rat) remCap
    let cass := applyRateRat cassRate cassBase
    let pitBase := RatUtil.clampNonneg ((f.grossPaymentBani : Rat) - cass)
    .value {
      withholdingApplies := true
      cassBaseThisPaymentExactBani := cassBase
      cassWithheldExactBani := cass
      pitBaseExactBani := pitBase
      finalPitWithheldExactBani := applyRateRat pitStandardRate pitBase
      remittanceDayOfNextMonth := 25
    }

/-- `Art. 68^1` sports contract withholding
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt68s1Sports (f : Art68s1SportsFacts) : Verdict Art68s1SportsResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani).bind fun wage =>
    (RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval (ymd f.incomeYear 1 1)).bind
      (evalArt68s1SportsAtJanuaryWage wage · f)

/-- Statutory tax route for ANRP claim payments (`Arts. 62, 68^2, 114(2)(k^1), 115(1^2),(2^1), 116`). -/
inductive AnrpTaxRoute where
  | nonTaxableOriginalOwnerOrHeir
  | independentActivityArt68s2
  | otherSourcesArt114_2_k1
deriving DecidableEq, Repr

/-- Per-operation ANRP receipt within a fiscal year (`Arts. 68^2, 114(2)(k^1), 115(1^2)-(2^1), 116(1^1)-(3^2)`). -/
structure AnrpOperation where
  grossPaymentBani : Nat           -- Gross sum paid by CEC Bank in this operation
  totalClaimRightValueBani : Nat   -- Art. 116(3^2): total claim right face value (equals grossPaymentBani when paid in full)
  documentedTotalCostBani : Nat    -- Art. 116(2)(b),(3): documented total acquisition/operation cost for that claim right
  hasExpenseSubstantiation : Bool  -- Art. 115(2) vs (2^1): false -> final 10% withholding; true -> advance & annual D212 settlement
deriving DecidableEq, Repr

/-- The Art. 68^2 CEC Bank advance is known before the taxpayer's real-system annual
    assessment. The independent-activity threshold and assignee status are required. -/
def evalArt68s2AnrpAdvance (isOwnerOrHeir : Bool) (criteria : Nat) (grossBani : Nat) : Option Rat :=
  if isOwnerOrHeir || criteria < 4 || criteria > 7 then none
  else some (applyRateRat pitStandardRate (grossBani : Rat))

/-- Input facts for `Arts. 68^2, 114(2)(k^1), 115(1^2)-(2^1), 116(1^1)-(3^2), 123(8)` ANRP annual settlement. -/
structure Art68s2AnrpFacts where
  operations : List AnrpOperation        -- All ANRP payments collected during the fiscal year
  isOriginalOwnerOrHeir : Bool
  art7CriteriaMetCount : Nat
  annualRealSystemPitDueBani : Nat       -- Used when independentActivityArt68s2 applies (>= 4 criteria)
deriving DecidableEq, Repr

/-- Output of `Arts. 68^2 / 114(2)(k^1) / 115(1^2)-(2^1) / 116(1^1)-(3^2) / 123(8)` ANRP advance & settlement. -/
structure Art68s2AnrpResult where
  route : AnrpTaxRoute
  qualifiedAsIndependentActivity : Bool
  isFinalWithholdingOnly : Bool
  finalWithholdingTaxExactBani : Rat          -- Art. 115(1^2),(2): 10% final withholding on undocumented < 4-criteria ops (not creditable)
  advanceWithheldByCecBankExactBani : Rat     -- Arts. 68^2, 115(2^1), 123(8): 10% creditable CEC Bank advances ONLY
  annualAssessmentPitDueExactBani : Rat       -- Arts. 68^2, 116(1^1)-(3^2): annual D212 PIT on documented / independent-activity ops ONLY
  totalAnnualPitExactBani : Rat               -- finalWithholdingTaxExactBani + annualAssessmentPitDueExactBani
  annualSettlementDiffExactBani : Rat         -- annualAssessmentPitDueExactBani - advanceWithheldByCecBankExactBani
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Arts. 68^2(1)-(5), 114(2)(k^1), 115(1^2)-(2^1), 116(1^1)-(3^2), 123(8)`:
    - Original owner / heir: non-taxable (`0` final, `0` advance, `0` annual assessment, `0` settlement).
    - Assignee meeting `≥ 4` `Art. 7 pct. 3` criteria: independent-activity route (`Art. 68^2`),
      `0` final withholding; 10% CEC Bank advance summed across all operations credited against `annualRealSystemPitDueBani`.
    - Assignee meeting `< 4` criteria: other-source route (`Art. 114(2)(k^1)`):
      - Per operation WITHOUT expense substantiation (`Art. 115(2)`): 10% CEC withholding is FINAL
        (`finalWithholdingTaxExactBani`, NOT added to `advanceWithheldByCecBankExactBani` or `annualAssessmentPitDueExactBani`).
      - Per operation WITH expense substantiation (`Art. 115(2^1)` & `Art. 116(2)(b),(3^2)`): 10% CEC withholding is a
        creditable ADVANCE (`advanceWithheldByCecBankExactBani`), and annual D212 tax (`annualAssessmentPitDueExactBani`) is 10% of
        `max(0, gross - totalCost * gross / totalClaimRightValue)` (blocking invalid instalment fractions where
        `totalClaimRightValue < gross` or `totalClaimRightValue == 0` on positive gross).
      - `totalAnnualPitExactBani = finalWithholdingTaxExactBani + annualAssessmentPitDueExactBani` and
        `annualSettlementDiffExactBani = annualAssessmentPitDueExactBani - advanceWithheldByCecBankExactBani`. -/
def evalArt68s2Anrp (f : Art68s2AnrpFacts) : Verdict Art68s2AnrpResult :=
  if f.isOriginalOwnerOrHeir then
    .value {
      route := .nonTaxableOriginalOwnerOrHeir
      qualifiedAsIndependentActivity := false
      isFinalWithholdingOnly := false
      finalWithholdingTaxExactBani := 0
      advanceWithheldByCecBankExactBani := 0
      annualAssessmentPitDueExactBani := 0
      totalAnnualPitExactBani := 0
      annualSettlementDiffExactBani := 0
      remittanceDayOfNextMonth := 0
    }
  else
    let remDay : Nat := if f.operations.isEmpty then 0 else 25
    if 4 ≤ f.art7CriteriaMetCount then
      let totalCecAdvance : Rat :=
        RatUtil.sumRat (f.operations.map fun op => applyRateRat pitStandardRate (op.grossPaymentBani : Rat))
      let annualAssess : Rat := (f.annualRealSystemPitDueBani : Rat)
      .value {
        route := .independentActivityArt68s2
        qualifiedAsIndependentActivity := true
        isFinalWithholdingOnly := false
        finalWithholdingTaxExactBani := 0
        advanceWithheldByCecBankExactBani := totalCecAdvance
        annualAssessmentPitDueExactBani := annualAssess
        totalAnnualPitExactBani := annualAssess
        annualSettlementDiffExactBani := annualAssess - totalCecAdvance
        remittanceDayOfNextMonth := remDay
      }
    else
      let allValid : Bool :=
        f.operations.all fun op =>
          !op.hasExpenseSubstantiation || op.grossPaymentBani == 0 ||
            (0 < op.totalClaimRightValueBani && decide (op.grossPaymentBani ≤ op.totalClaimRightValueBani))
      if !allValid then
        .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 116032)
      else
        let finalTax : Rat :=
          RatUtil.sumRat (f.operations.map fun op =>
            if !op.hasExpenseSubstantiation then applyRateRat pitStandardRate (op.grossPaymentBani : Rat) else 0)
        let advanceTax : Rat :=
          RatUtil.sumRat (f.operations.map fun op =>
            if op.hasExpenseSubstantiation then applyRateRat pitStandardRate (op.grossPaymentBani : Rat) else 0)
        let opAnnualAssessTax (op : AnrpOperation) : Rat :=
          if !op.hasExpenseSubstantiation || op.grossPaymentBani == 0 then
            0
          else
            let allocatedCost : Rat :=
              ((op.documentedTotalCostBani : Rat) * (op.grossPaymentBani : Rat)) /
                (op.totalClaimRightValueBani : Rat)
            let netOp : Rat := RatUtil.clampNonneg ((op.grossPaymentBani : Rat) - allocatedCost)
            applyRateRat pitStandardRate netOp
        let annualAssess : Rat := RatUtil.sumRat (f.operations.map opAnnualAssessTax)
        let allFinal : Bool := f.operations.all fun op => !op.hasExpenseSubstantiation
        .value {
          route := .otherSourcesArt114_2_k1
          qualifiedAsIndependentActivity := false
          isFinalWithholdingOnly := allFinal
          finalWithholdingTaxExactBani := finalTax
          advanceWithheldByCecBankExactBani := advanceTax
          annualAssessmentPitDueExactBani := annualAssess
          totalAnnualPitExactBani := finalTax + annualAssess
          annualSettlementDiffExactBani := annualAssess - advanceTax
          remittanceDayOfNextMonth := remDay
        }

/-- Input facts for `Art. 68^3` short-term accommodation services (tourism economic operator, `≥ 2026`). -/
structure Art68s3AccommFacts where
  incomeYear : Nat
  grossReceiptsBani : Nat
  platformCommissionRetainedBani : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 68^3` / `Art. 85` accommodation / short-term room tax calculation. -/
structure ShortTermAccommResult where
  statutoryGrossExactBani : Rat
  flatDeduction30ExactBani : Rat
  netAnnualIncomeExactBani : Rat
  finalAnnualPitExactBani : Rat
deriving DecidableEq, Repr

/-- `Art. 68^3(1)-(12)` & `Art. 133(34)`: Gated to `incomeYear ≥ 2026` (2025 tourist income uses
    realization-year rules outside snapshot); gross excludes platform commission, 30% flat deduction, 10% final PIT. -/
def evalArt68s3ShortTermAccommodation (f : Art68s3AccommFacts) : Verdict ShortTermAccommResult :=
  if f.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else if f.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 5, Art. XIII(2)(b) (Art. 68^3)
    .blocked (.beforeCoverage law239WordingFirstDay)
  else
    let gross := RatUtil.clampNonneg ((f.grossReceiptsBani : Rat) - (f.platformCommissionRetainedBani : Rat))
    let ded := applyRateRat shortTermAccommDeductionRate gross
    let net := gross - ded
    .value {
      statutoryGrossExactBani := gross
      flatDeduction30ExactBani := ded
      netAnnualIncomeExactBani := net
      finalAnnualPitExactBani := applyRateRat pitStandardRate net
    }

/-- `Art. 69^1(2)-(3)` / `Art. 73(2)-(3)`: Is the real system binding in `evalYear` under an option
    exercised for `optYear` with optional requested `revertYear` and timely D212 filing proof?
    - Blocks invalid mid-cycle `revertYear` (`.conflict 6901`).
    - Blocks missing timely-D212 evidence (`timelyD212Filed = none`) when reversion is requested (`.conflict 69012`).
    - When `timelyD212Filed = some false` (late filing), auto-renewal keeps the taxpayer in the real system! -/
def evalRealSystemByOption (optYear : Int) (revertYear : Option Int)
    (timelyD212Filed : Option Bool) (evalYear : Int) : Verdict Bool :=
  match revertYear with
  | none => .value (decide (optYear ≤ evalYear))
  | some r =>
      if !art69s1RevertYearValid optYear r then
        .blocked (.conflict BlockId.conflictArt69s1InvalidRevertYear 6901)
      else match timelyD212Filed with
        | none => .blocked (.conflict BlockId.conflictArt69s1MissingTimelyD212 69012)
        | some false => .value (decide (optYear ≤ evalYear))
        | some true => .value (decide (optYear ≤ evalYear) && decide (evalYear < r))

/-- Regime determination under `Arts. 69` & `69^1`. -/
inductive IndependentRegime where
  | incomeNorm
  | mandatoryRealSystem
  | optedRealSystemLocked
deriving DecidableEq, Repr

/-- Input facts for `Arts. 69` & `69^1` income-norm eligibility (**Div 4**). -/
structure Art69EligibilityFacts where
  isLiberalProfession : Bool
  inNomenclatorCaen : Bool
  hasMixedNonNormActivity : Bool
  priorYearGrossBani : Nat
  priorYearBnrAnnualAvg : Option BnrRate
  optedRealSystemYear : Option Int
  requestedRevertYear : Option Int
  timelyRevertD212Filed : Option Bool
  evalYear : Int
deriving Repr

/-- **Div 4 Resolution (`Arts. 69(1),(7),(9)` & `69^1(1)-(3)`)**: Enforces 2-year parity auto-renewal
    with timely D212 validation (blocking mid-cycle or unverified revert requests) and short-circuits
    mandatory disqualifiers & active opt-in before requesting prior-year BNR annual average rate. -/
def evalArt69NormEligibilityOnCoveredYearWith (bnrKey : FactKey) (f : Art69EligibilityFacts) :
    Verdict IndependentRegime :=
  if f.isLiberalProfession || !f.inNomenclatorCaen || f.hasMixedNonNormActivity then
    .value .mandatoryRealSystem
  else
    let optVerdict : Verdict Bool :=
      match f.optedRealSystemYear with
      | none => .value false
      | some o => evalRealSystemByOption o f.requestedRevertYear f.timelyRevertD212Filed f.evalYear
    Core.Verdict.bind optVerdict fun isOpted =>
      if isOpted then .value .optedRealSystemLocked
      else if f.priorYearGrossBani == 0 then .value .incomeNorm
      else match f.priorYearBnrAnnualAvg with
        | none => .blocked (.missing [bnrKey])
        | some avgRate =>
            if eurWholeToBaniRat 25000 avgRate < (f.priorYearGrossBani : Rat) then
              .value .mandatoryRealSystem
            else
              .value .incomeNorm

def evalArt69NormEligibilityOnCoveredYear (f : Art69EligibilityFacts) : Verdict IndependentRegime :=
  evalArt69NormEligibilityOnCoveredYearWith (.inputFact "f_prior_year_bnr_annual_avg" []) f

/-- Public rule of `evalArt69NormEligibilityOnCoveredYear`. When the evaluated year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt69NormEligibility (f : Art69EligibilityFacts) : Verdict IndependentRegime :=
  if f.evalYear < (firstCoveredIncomeYear : Int) then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt69NormEligibilityOnCoveredYear f

/-- Per-activity norm specification under `Art. 69(3),(5),(6),(10)`. -/
structure Art69ActivityNorm where
  publishedAnnualNormBani : Nat
  activeDaysInYear : Nat
  correctionFactorNum : Nat
  correctionFactorDen : Nat
deriving DecidableEq, Repr

/-- Input facts for `Art. 69(3),(5),(6),(10)` & `Art. 69^2` income-norm PIT computation (**Div 4**). -/
structure Art69NormTaxFacts where
  incomeYear : Nat
  activities : List Art69ActivityNorm
  jan1MinimumWageBani : Option Nat
  totalDaysInYear : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 69` / `Art. 69^2` income-norm PIT computation. -/
structure Art69NormTaxResult where
  summedNormsExactBani : Rat
  proratedNormExactBani : Rat
  adjustedNormExactBani : Rat
  annualPitExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 4 Resolution (`Art. 69(3),(5),(6),(10)` & `Art. 69^2(1)`)**: Rejects empty activity list
    (`.conflict 6906`), zero year length or denominator (`.conflict 6905`), a year length that
    differs from the calendar (`.conflict 690501`), days outside the activity range
    (`clauseIdArt69InvalidActiveDays`), and any published norm below `12 * Jan 1 MW`
    (`.conflict 6903`), then prorates & adjusts EACH activity
    individually before summing (`(5),(6),(10)`) and applying 10% PIT (`Art. 69^2(1)`). -/
def evalArt69NormTaxAtJanuaryWage (jan1MinimumWageBani : Nat) (f : Art69NormTaxFacts) :
    Verdict Art69NormTaxResult :=
  if f.activities.isEmpty then
    .blocked (.conflict BlockId.conflictArt69EmptyActivities 6906)
  else if f.totalDaysInYear == 0 || f.activities.any (·.correctionFactorDen == 0) then
    .blocked (.conflict BlockId.conflictArt69ZeroYearDays 6905)
  else if f.totalDaysInYear != (if isLeapYear f.incomeYear then 366 else 365) then
    .blocked (.conflict 690501 690501)
  else if f.activities.any (fun a => a.activeDaysInYear == 0 || f.totalDaysInYear < a.activeDaysInYear) then
    let invalid := Art68s1_73.clauseIdArt69InvalidActiveDays
    .blocked (.conflict invalid invalid)
  else
    let floor12 : Nat := 12 * jan1MinimumWageBani
    if !(f.activities.all fun a => decide (floor12 ≤ a.publishedAnnualNormBani)) then
      .blocked (.conflict BlockId.conflictArt69NormBelow12MinimumWage 6903)
    else
      let totalPub : Rat := RatUtil.sumRat (f.activities.map fun a => (a.publishedAnnualNormBani : Rat))
      -- HG 1/2016 IV point 8(10) uses 365 for partial years. Apply the reported
      -- multiplier separately, so the shared Art. 69 calculation uses no percentage adjustments.
      let prorated := fun (a : Art69ActivityNorm) =>
        Art68s1_73.adjustArt69ActivityNorm a.publishedAnnualNormBani a.activeDaysInYear f.totalDaysInYear 0 0
      let totalProrated : Rat := RatUtil.sumRat (f.activities.map prorated)
      let totalAdjusted : Rat := RatUtil.sumRat (f.activities.map fun a =>
        (prorated a * (a.correctionFactorNum : Rat)) / (a.correctionFactorDen : Rat))
      .value {
        summedNormsExactBani := totalPub
        proratedNormExactBani := totalProrated
        adjustedNormExactBani := totalAdjusted
        annualPitExactBani := applyRateRat pitStandardRate totalAdjusted
      }

/-- `Art. 69` income-norm tax
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt69NormTax (f : Art69NormTaxFacts) : Verdict Art69NormTaxResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani).bind
    (evalArt69NormTaxAtJanuaryWage · f)

/-!
## 5. Intellectual Property & Rental Income (`Arts. 72, 72^1, 73, 84, 84^1, 85`)
-/

inductive IpCategory where
  | standardCreator
  | heirsExploitation
  | resaleRight
  | privateCopyComp
deriving DecidableEq, Repr

structure IpIncomeFacts where
  grossBani : Nat
  category : IpCategory
  ogcFeesBani : Nat
  payerHasBookkeepingObligation : Bool
  payeeIsAssociationOrBookkeepingEntity : Bool
  optedRealSystemYear : Option Int
  requestedRevertYear : Option Int
  timelyRevertD212Filed : Option Bool
  evalYear : Int
deriving DecidableEq, Repr

structure IpIncomeResult where
  usesRealSystemArt68 : Bool
  finalWithholdingByPayer : Bool
  flatDeductionExactBani : Rat
  netIncomeExactBani : Rat
  pitDueExactBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Arts. 72, 72^1, 73`: IP income taxation enforcing `Art. 73(2)-(3)` 2-year option parity & timely D212,
    40% flat deduction for standard creators, and OGC-fee deduction for heirs/resale/private-copy. -/
def evalIpIncomeOnCoveredYear (f : IpIncomeFacts) : Verdict IpIncomeResult :=
  let optVerdict : Verdict Bool :=
    match f.optedRealSystemYear with
    | none => .value false
    | some o => evalRealSystemByOption o f.requestedRevertYear f.timelyRevertD212Filed f.evalYear
  Core.Verdict.bind optVerdict fun isOpted =>
    if isOpted then
      .value {
        usesRealSystemArt68 := true, finalWithholdingByPayer := false
        flatDeductionExactBani := 0, netIncomeExactBani := 0, pitDueExactBani := 0, remittanceDayOfNextMonth := 0
      }
    else
      let gross : Rat := (f.grossBani : Rat)
      let (ded, net) :=
        match f.category with
        | .standardCreator =>
            let d := applyRateRat ipFlatDeductionRate gross
            (d, gross - d)
        | .heirsExploitation | .resaleRight | .privateCopyComp =>
            let d : Rat := (f.ogcFeesBani : Rat)
            (d, RatUtil.clampNonneg (gross - d))
      let withheld := f.payerHasBookkeepingObligation && !f.payeeIsAssociationOrBookkeepingEntity
      .value {
        usesRealSystemArt68 := false
        finalWithholdingByPayer := withheld
        flatDeductionExactBani := ded
        netIncomeExactBani := net
        pitDueExactBani := applyRateRat pitStandardRate net
        remittanceDayOfNextMonth := if withheld then 25 else 0
      }

/-- Public rule of `evalIpIncomeOnCoveredYear`. When the evaluated year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalIpIncome (f : IpIncomeFacts) : Verdict IpIncomeResult :=
  if f.evalYear < (firstCoveredIncomeYear : Int) then .blocked (.beforeCoverage firstCoveredDay)
  else evalIpIncomeOnCoveredYear f

inductive LeaseKind where
  | ordinary
  | agriculturalLease
  | ownerShortTermRooms
deriving DecidableEq, Repr

inductive RegistrationRole where
  | soleHolder
  | designatedHolder
  | otherCoHolder
  | notDesignatedYet
deriving DecidableEq, Repr

inductive RegistrationStatus where
  | exempt
  | otherHolderFiles
  | designateHolder (deadline : Day)
  | mustRegister (deadline : Day)
deriving DecidableEq, Repr

open RoFiscal.Procedure.CpfBridge in
/-- CF Art. 83(5) for a lease or amendment. CPF Art. 75 and CPC Art. 181 exclude both
    boundary days from the thirty clear days and roll a non-working deadline forward.
    `Legea 239/2025 Art. XII pct. 7` replaced `Art. 83` from 1 January 2026 (`Art. XIII alin. (2) lit. b)`:
    from income of 2026). For an event of 2025 the duty is `Art. 83(6)` as it stood on 1 January,
    15 March and 31 December 2025 (`fiscal_code_dated_articles.json`), with the same words:
    "în termen de cel mult 30 de zile de la încheierea/producerea modificării acestuia", for income
    "altele decât veniturile din arendare și cele din închirierea în scop turistic a camerelor".
    Selecting `.ownerShortTermRooms` presupposes that the owner's letting meets the definition
    in `Art. 83(3)` for that year. The rule takes this classification as an input. For 2025
    `Art. 83(6)` excludes "cele din închirierea în scop turistic a camerelor situate în locuințe
    proprietate personală", and from 2026 `Art. 83(5)` excludes "cele din închirierea pe termen scurt
    de către proprietari a camerelor situate în locuințe proprietate personală". -/
def evalLeaseRegistration (kind : LeaseKind) (landlord : RegistrationRole) (eventDay : Day) :
    Verdict RegistrationStatus :=
  if eventDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else
    match kind, landlord with
    | .ownerShortTermRooms, _ => .value .exempt
    | .agriculturalLease, _ => .value .exempt
    | .ordinary, .otherCoHolder => .value .otherHolderFiles
    | .ordinary, .notDesignatedYet =>
        Core.Verdict.map .designateHolder (evalNextWorkingDayVerdict (eventDay + 31))
    | .ordinary, _ => Core.Verdict.map .mustRegister (evalNextWorkingDayVerdict (eventDay + 31))

inductive RentalChannel where
  | individualTenantArt84
  | agriculturalLeaseArt84
  | legalPersonPayerCashArt84s1
  | legalPersonPayerInKindOrDepositArt84s1_8
deriving DecidableEq, Repr

structure RentalFacts where
  channel : RentalChannel
  contractualRentBani : Nat
  landlordExpensesPaidByTenantBani : Nat
deriving DecidableEq, Repr

structure RentalResult where
  grossExactBani : Rat
  flatDeduction20ExactBani : Rat
  netIncomeExactBani : Rat
  pitDueExactBani : Rat
  withheldFinalByPayer : Bool
  requiresD212ByLandlord : Bool
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Arts. 84 & 84^1`: preserve fractions of a ban until the applicable tax rounding step. -/
private def rentalFromGross (channel : RentalChannel) (gross : Rat) : RentalResult :=
  let ded := applyRateRat evalRentalFlatDeductionRate gross
  let net := gross - ded
  let withheld :=
    match channel with
    | .agriculturalLeaseArt84 | .legalPersonPayerCashArt84s1 => true
    | .individualTenantArt84 | .legalPersonPayerInKindOrDepositArt84s1_8 => false
  { grossExactBani := gross
    flatDeduction20ExactBani := ded
    netIncomeExactBani := net
    pitDueExactBani := applyRateRat pitStandardRate net
    withheldFinalByPayer := withheld
    requiresD212ByLandlord := !withheld
    remittanceDayOfNextMonth := if withheld then 25 else 0 }

/-- Rent in lei with tenant-paid costs that legally fall to the landlord. -/
def evalArt84Rental (f : RentalFacts) : RentalResult :=
  rentalFromGross f.channel ((f.contractualRentBani : Rat) + (f.landlordExpensesPaidByTenantBani : Rat))

/-- One ordinary monetary rental payment from an accounting entity. rateDay is the Art. 84^1(2)
    reference day. The taxpayer supplies its rate. Publication and accounting dates are not inferred. -/
structure RentalEurPayment where
  paymentDay : Day
  rateDay : Day
  rentCents : Nat
  bnrRate : BnrRate
  landlordExpensesPaidByTenantBani : Nat
deriving Repr

structure RentalEurResult where
  grossExactBani : Rat
  flatDeduction20ExactBani : Rat
  netIncomeExactBani : Rat
  pitDueExactBani : Rat
  withheldArt66Bani : Int
  withheldFinalByPayer : Bool
  requiresD212ForRentPit : Bool
  /-- Art. 83(5): registration of the lease or amendment is separate from filing income tax. -/
  registrationPeriodDays : Nat := 30
  remittanceDayOfNextMonth : Nat
  bucketBCassBaseBani : Nat
  bucketBCassDueExactBani : Rat
deriving DecidableEq, Repr

/-- Art. 84^1(1)-(6): EUR-linked contractual rent payable in lei, converted and taxed at each
    payment. Arts. 156, 170(3)-(4)(c), 174^1: annual CASS before credits for a non-exempt person,
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`). An income year
    before the wage schedule starts is blocked with `beforeCoverage`.
    In-kind-only rent, deposits applied to rent, farm leases and short stays have separate rules. -/
def evalArt84s1CompanyEur (incomeYear : Nat) (payments : List RentalEurPayment)
    (otherBucketBNetBani : Nat) : Verdict RentalEurResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani incomeYear none).bind fun jan1MinWageBani =>
    if payments.isEmpty ||
        payments.any (fun p => p.paymentDay < ymd incomeYear 1 1 ||
          ymd (incomeYear + 1) 1 1 ≤ p.paymentDay || p.rateDay != p.paymentDay - 1) then
      .blocked (.outOfScope 84102)
    else
      let gross (p : RentalEurPayment) : Rat :=
        (p.rentCents : Rat) * (p.bnrRate.ron4 : Rat) / 10000 + (p.landlordExpensesPaidByTenantBani : Rat)
      let annual := rentalFromGross .legalPersonPayerCashArt84s1
        (payments.foldl (fun acc p => acc + gross p) 0)
      let withheld := payments.foldl (fun acc p =>
        let item := rentalFromGross .legalPersonPayerCashArt84s1 (gross p)
        acc + roundArt66HalfDownRat item.pitDueExactBani) (0 : Int)
      let base := RoFiscal.Calculations.AnnualReturn.computeBucketBCassBase jan1MinWageBani
        (annual.netIncomeExactBani + (otherBucketBNetBani : Rat))
      .value {
        grossExactBani := annual.grossExactBani
        flatDeduction20ExactBani := annual.flatDeduction20ExactBani
        netIncomeExactBani := annual.netIncomeExactBani
        pitDueExactBani := annual.pitDueExactBani
        withheldArt66Bani := withheld
        withheldFinalByPayer := annual.withheldFinalByPayer
        requiresD212ForRentPit := annual.requiresD212ByLandlord
        remittanceDayOfNextMonth := annual.remittanceDayOfNextMonth
        bucketBCassBaseBani := base
        bucketBCassDueExactBani := RoFiscal.Calculations.AnnualReturn.d212CassRate.exactBani (base : Int) }

/-- At the six-wage threshold, the landlord can owe CASS despite final income tax withholding. -/
theorem company_rent_cass_at_six_wages :
    let p : RentalEurPayment := {
      paymentDay := ymd 2026 1 5, rateDay := ymd 2026 1 4, rentCents := 50000
      bnrRate := ⟨50000, by decide⟩, landlordExpensesPaidByTenantBani := 0 }
    (match evalArt84s1CompanyEur 2026 [p] 2230000 with
      | .value r => r.withheldFinalByPayer && !r.requiresD212ForRentPit &&
          r.netIncomeExactBani == 200000 && r.withheldArt66Bani == 20000 && r.bucketBCassDueExactBani == 243000
      | _ => false) = true ∧
      evalArt84s1CompanyEur 2026 [{ p with rateDay := p.paymentDay }] 0 = .blocked (.outOfScope 84102) := by
  decide +kernel

/-- Input facts for **Div 5 Resolution (`Arts. 83(3), 85(1)-(11), 133(35)`)**. A fact left `none` is asked
    by the rule when the income year reads it. -/
structure Art85ShortTermFacts where
  incomeYear : Nat
  roomsCount : Option Nat := none
  /-- From 2026, `Art. 83(3)`: the longest uninterrupted stay of one guest in a room, in days. -/
  maxContinuousDaysSingleGuest : Option Nat := none
  isArt68_sup3_TourismOperator : Option Bool := none
  /-- From 2026: the receipts of the rooms before the commission a platform retained. -/
  grossReceiptsBani : Option Nat := none
  /-- From 2026: the commission a platform retained from the receipts. -/
  platformCommissionRetainedBani : Option Nat := none
  /-- Income of 2025 only: the annual income of the rooms set on the annual income norm, which
      `Art. 85(2)` as worded in 2025 leaves to an order of the tourism minister. It is the norm as
      adjusted under `Art. 85(4^2)` and reduced to the months let under `Art. 85(4^3)-(4^5)`. -/
  annualNormIncomeBani : Option Nat := none
  /-- Income of 2025 only: the days that the tourist who stayed longest spent in the rooms during the
      calendar year, all stays together. `Art. 83(3)` as worded in 2025 lets the rooms "oricărei
      persoane" for "maximum 30 de zile într-un an calendaristic". -/
  longestYearlyStayDays : Option Nat := none
  /-- Income of 2025 only: the rooms let passed five in a fiscal year before the income year.
      `Art. 83(5)` as worded in 2025: "În cazul depășirii numărului de 5 camere de închiriat în cursul
      anului fiscal, începând cu anul fiscal următor determinarea venitului net se realizează în sistem
      real". -/
  roomLimitPassedEarlier : Option Bool := none
deriving DecidableEq, Repr

/-- The annual income norm of rooms let for tourism in 2025 is set by order and is not stored. -/
def factKeyArt85AnnualIncomeNorm : FactKey := .transitionalAct 8502001

/-- The days of the calendar year that one tourist stayed in rooms let in 2025, all stays together. -/
def factKeyArt83YearlyStayDays : FactKey := .transitionalAct 8303001

/-- Whether the income comes from accommodation of `Art. 68^3` rather than from rooms let under `Art. 85`. -/
def factKeyArt85TourismOperator : FactKey := .transitionalAct 8501002

/-- The number of rooms in personal homes that the owner lets. -/
def factKeyArt85RoomsCount : FactKey := .transitionalAct 8501001

/-- From 2026, the longest uninterrupted stay of one guest in a room. -/
def factKeyArt83ContinuousStayDays : FactKey := .transitionalAct 8303002

/-- From 2026, the receipts of the rooms before the commission a platform retained. -/
def factKeyArt85GrossReceipts : FactKey := .transitionalAct 8502002

/-- From 2026, the commission a platform retained from the receipts. -/
def factKeyArt85PlatformCommission : FactKey := .transitionalAct 8502003

/-- **Div 5 Resolution (`Arts. 83(3), 85(1)-(11), 133(35)`)**: blocks an income year before 2025
    (`.beforeCoverage firstCoveredDay`) before it asks for any fact, then excludes `Art. 68^3` tourism
    operators (`.outOfScope 6803`). The most rooms of the regime come from the schedule
    `touristRoomsRentalMaximum` on 1 January of the income year: "între una și 5 camere inclusiv" in 2025
    and "între 1 și 7 camere inclusiv" from 2026 (`.outOfScope 8501` above it).
    Income of 2025 follows `Art. 85` as worded in 2025 (`fiscal_code_dated_articles.json`, kept for that
    income by `Art. 220^8(6)`): the rooms "datorează un impozit pe venitul stabilit ca normă anuală de venit"
    (`Art. 85(1)`), at "cotei de 10%" of that income (`Art. 85(6)`). A tourist stays at least 24 hours and
    "maximum 30 de zile într-un an calendaristic" (`Art. 83(3)` of 2025), counted over all stays of the
    year, so the rule asks for `longestYearlyStayDays` (`.outOfScope 8303` above 30). The norm comes from
    an order that is not stored, so the rule asks for `annualNormIncomeBani`. Receipts and commissions
    do not enter the 2025 tax. From 2026 the longest uninterrupted stay is at most 30 days
    (`.outOfScope 8303`), and the rule applies the 30% flat deduction and 10% final PIT to the receipts
    net of the platform commission. A known number of rooms outside the range answers `.outOfScope 8501`
    before the operator status is asked. -/
def evalArt85ShortTermRooms (f : Art85ShortTermFacts) : Verdict ShortTermAccommResult :=
  if f.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
  (RoFiscal.Parameters.Income.touristRoomsRentalMaximum.eval (ymd f.incomeYear 1 1)).bind fun maxRooms =>
  let wordingOf2025 : Bool := decide (ymd f.incomeYear 1 1 < law239WordingFirstDay)
  -- A known fact that excludes art. 85 answers whatever the operator status.
  if f.roomsCount.any (fun rooms => rooms < 1 || maxRooms < rooms) then
    .blocked (.outOfScope BlockId.outOfScopeArt85RoomsRange)
  else if wordingOf2025 && f.roomLimitPassedEarlier == some true then
    .blocked (.outOfScope BlockId.outOfScopeArt83_5RoomLimitPassedEarlier)
  else
  match f.isArt68_sup3_TourismOperator, f.roomsCount with
  | none, _ => .blocked (.missing [factKeyArt85TourismOperator])
  | some true, _ => .blocked (.outOfScope BlockId.outOfScopeArt68s3OperatorInArt85)
  | some false, none => .blocked (.missing [factKeyArt85RoomsCount])
  | some false, some _ =>
  if wordingOf2025 then
      if f.roomLimitPassedEarlier.isNone then .blocked (.missing [factKeyArt83RoomLimitPassedEarlier]) else
      match f.longestYearlyStayDays with
      | none => .blocked (.missing [factKeyArt83YearlyStayDays])
      | some days =>
          if days == 0 || 30 < days then
            .blocked (.outOfScope BlockId.outOfScopeArt85Over30Days)
          else
            match f.annualNormIncomeBani with
            | none => .blocked (.missing [factKeyArt85AnnualIncomeNorm])
            | some norm =>
                .value {
                  statutoryGrossExactBani := (norm : Rat)
                  flatDeduction30ExactBani := 0
                  netAnnualIncomeExactBani := (norm : Rat)
                  finalAnnualPitExactBani := applyRateRat pitStandardRate (norm : Rat)
                }
  else
    match f.maxContinuousDaysSingleGuest with
    | none => .blocked (.missing [factKeyArt83ContinuousStayDays])
    | some days =>
        if days == 0 || 30 < days then
          .blocked (.outOfScope BlockId.outOfScopeArt85Over30Days)
        else
          match f.grossReceiptsBani, f.platformCommissionRetainedBani with
          | some receipts, some commission =>
              let gross := RatUtil.clampNonneg ((receipts : Rat) - (commission : Rat))
              let ded := applyRateRat shortTermAccommDeductionRate gross
              let net := gross - ded
              .value {
                statutoryGrossExactBani := gross
                flatDeduction30ExactBani := ded
                netAnnualIncomeExactBani := net
                finalAnnualPitExactBani := applyRateRat pitStandardRate net
              }
          | receipts, commission =>
              .blocked (.missing ((if receipts.isNone then [factKeyArt85GrossReceipts] else []) ++
                (if commission.isNone then [factKeyArt85PlatformCommission] else [])))

/-- Rooms let for tourism by their owner in 2025 follow the wording of 2025: the lease is not
    registered (`Art. 83(6)`), the tax is 10% of the annual income on the norm the user gives
    (`Art. 85(1)`, `(6)`), so 30,000 lei give 3,000 lei, and without the norm the rule asks for it.
    The 30 days of `Art. 83(3)` count every stay of one tourist in the calendar year: two stays of
    20 days make 40 and leave the regime, and without the days the rule asks for them.
    Rooms that passed five in an earlier fiscal year leave the norm under `Art. 83(5)` of 2025, and
    without that fact the rule asks for it. The 2026 wording has no such rule.
    An income year before 2025 is before coverage, also for a tourism operator. -/
theorem rooms_let_in_2025_follow_the_2025_wording :
    evalLeaseRegistration .ownerShortTermRooms .soleHolder (ymd 2025 6 2) = .value .exempt ∧
    Core.Verdict.map (·.finalAnnualPitExactBani) (evalArt85ShortTermRooms {
      incomeYear := 2025, roomsCount := some 3, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0
      roomLimitPassedEarlier := some false,
      annualNormIncomeBani := some 3000000, longestYearlyStayDays := some 30 }) = .value 300000 ∧
    evalArt85ShortTermRooms {
      incomeYear := 2025, roomsCount := some 3, maxContinuousDaysSingleGuest := some 20
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0
      roomLimitPassedEarlier := some false,
      annualNormIncomeBani := some 3000000, longestYearlyStayDays := some 40 } =
      .blocked (.outOfScope BlockId.outOfScopeArt85Over30Days) ∧
    evalArt85ShortTermRooms {
      incomeYear := 2025, roomsCount := some 3, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0
      roomLimitPassedEarlier := some false,
      annualNormIncomeBani := some 3000000 } =
      .blocked (.missing [factKeyArt83YearlyStayDays]) ∧
    evalArt85ShortTermRooms {
      incomeYear := 2025, roomsCount := some 3, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0
      roomLimitPassedEarlier := some false,
      longestYearlyStayDays := some 10 } =
      .blocked (.missing [factKeyArt85AnnualIncomeNorm]) ∧
    evalArt85ShortTermRooms {
      incomeYear := 2025, roomsCount := some 6, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0
      roomLimitPassedEarlier := some false,
      annualNormIncomeBani := some 3000000, longestYearlyStayDays := some 10 } =
      .blocked (.outOfScope BlockId.outOfScopeArt85RoomsRange) ∧
    evalArt85ShortTermRooms { incomeYear := 2024 } = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt85ShortTermRooms { incomeYear := 2025 } = .blocked (.missing [factKeyArt85TourismOperator]) ∧
    -- Eight rooms leave art. 85 in 2026 whatever the operator status, so the status is not asked.
    evalArt85ShortTermRooms { incomeYear := 2026, roomsCount := some 8 } =
      .blocked (.outOfScope BlockId.outOfScopeArt85RoomsRange) ∧
    Core.Verdict.map (·.finalAnnualPitExactBani) (evalArt85ShortTermRooms {
      incomeYear := 2025, isArt68_sup3_TourismOperator := some false, roomsCount := some 3,
      longestYearlyStayDays := some 10, annualNormIncomeBani := some 3000000, roomLimitPassedEarlier := some false }) =
      .value 300000 ∧
    -- Art. 83(5) of 2025: three rooms in 2025 ask whether the rooms passed five in an earlier year, and
    -- rooms that did are taxed in the real system, whatever the operator status.
    evalArt85ShortTermRooms {
      incomeYear := 2025, isArt68_sup3_TourismOperator := some false, roomsCount := some 3,
      longestYearlyStayDays := some 10, annualNormIncomeBani := some 3000000 } =
      .blocked (.missing [factKeyArt83RoomLimitPassedEarlier]) ∧
    evalArt85ShortTermRooms { incomeYear := 2025, roomsCount := some 3, roomLimitPassedEarlier := some true } =
      .blocked (.outOfScope BlockId.outOfScopeArt83_5RoomLimitPassedEarlier) ∧
    Core.Verdict.map (·.finalAnnualPitExactBani) (evalArt85ShortTermRooms {
      incomeYear := 2026, isArt68_sup3_TourismOperator := some false, roomsCount := some 3,
      maxContinuousDaysSingleGuest := some 10, grossReceiptsBani := some 3000000,
      platformCommissionRetainedBani := some 0, roomLimitPassedEarlier := some true }) = .value 210000 ∧
    evalArt85ShortTermRooms {
      incomeYear := 2026, isArt68_sup3_TourismOperator := some false, roomsCount := some 3,
      maxContinuousDaysSingleGuest := some 10 } =
      .blocked (.missing [factKeyArt85GrossReceipts, factKeyArt85PlatformCommission]) ∧
    Core.Verdict.map (·.finalAnnualPitExactBani) (evalArt85ShortTermRooms {
      incomeYear := 2026, roomsCount := some 6, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 3000000, platformCommissionRetainedBani := some 0 }) =
      .value 210000 ∧
    evalArt85ShortTermRooms {
      incomeYear := 2024, roomsCount := some 3, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some true, grossReceiptsBani := some 0, platformCommissionRetainedBani := some 0 } =
      .blocked (.beforeCoverage firstCoveredDay) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-!
## 6. Annual Loss Carry-Forward, Bonification, D212, 3.5% Redirection & Co-Ownership
    (`Arts. 118, 121, 122, 123, 123^1, 124, 125`)
-/

/-- `Art. 118(6)`: No loss carry-forward for agricultural norms or final-tax categories. -/
def isArt118LossCarryforwardAllowed (isFinalTaxCategory isAgricultureNorm : Bool) : Bool :=
  !isFinalTaxCategory && !isAgricultureNorm

/-- **Div 6 Resolution (`Art. 118(2)(b), (2^2), (2^3), (2^4)`)**: Deduct proportional CAS and regular
    `Art. 174(1)` CASS (explicitly EXCLUDING the `Art. 174(6)` 6-MW top-up difference) from recalculated
    net income, capped at recalculated net so taxable base is always `≥ 0`. -/
def art118TaxableBaseAfterSsc (recalculatedNetExactBani : Rat) (deductibleCasExactBani : Rat)
    (deductibleCassArt174_1ExactBani : Rat) : Rat :=
  let netPos := RatUtil.clampNonneg recalculatedNetExactBani
  let sscTotal := RatUtil.clampNonneg deductibleCasExactBani + RatUtil.clampNonneg deductibleCassArt174_1ExactBani
  netPos - RatUtil.minRat netPos sscTotal

/-- Input facts for **Div 7 Resolution (`Art. 121`, `Art. 151(14)`, `Art. 174(17)`)**. -/
structure BonusFacts where
  incomeYear : Int
  liabilityBani : Nat
  enactedBudgetRateBp : Option Nat     -- 0..1000 basis points (0.00%..10.00%)
  paidWithinBudgetDeadline : Bool
  meetsBudgetLawConditions : Bool
deriving DecidableEq, Repr

structure BonusResult where
  bonusExactBani : Rat
  netPayableExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 7 Resolution (`Art. 121(1)-(2)`)**: Enforces `incomeYear ≥ 2021`, `≤ 10%` (`1000` bp),
    budget-law enactment, deadline, and statutory conditions. -/
def evalArt121Bonus (f : BonusFacts) : Verdict BonusResult :=
  if f.incomeYear < (firstCoveredIncomeYear : Int) then
    .blocked (.beforeCoverage firstCoveredDay)
  else match f.enactedBudgetRateBp with
    | none =>
        .value { bonusExactBani := 0, netPayableExactBani := (f.liabilityBani : Rat) }
    | some bp =>
        if 1000 < bp then
          .blocked (.conflict BlockId.conflictArt121RateOver10Pct 12101)
        else if !f.paidWithinBudgetDeadline || !f.meetsBudgetLawConditions then
          .value { bonusExactBani := 0, netPayableExactBani := (f.liabilityBani : Rat) }
        else
          let bon : Rat := ((f.liabilityBani : Rat) * (bp : Rat)) / 10000
          .value { bonusExactBani := bon, netPayableExactBani := (f.liabilityBani : Rat) - bon }

/-- `Art. 122(5)`: Pro-rata reduction for severe/accentuated disability exempt days (`Art. 60 pct. 1`). -/
def evalArt122DisabilityReduction (annualNetBani : Nat) (exemptDays totalYearDays : Nat) : Verdict Rat :=
  if totalYearDays == 0 || totalYearDays < exemptDays then
    .blocked (.conflict BlockId.conflictArt122InvalidDays 12205)
  else
    .value (((annualNetBani : Rat) * ((totalYearDays - exemptDays : Nat) : Rat)) / (totalYearDays : Rat))

/-- `Art. 122(6)`: Income categories exempt from D212 filing for PIT purposes. -/
inductive D212PitExemption where
  | finalWithholding | salaries | pensions | realEstateTransfer | prizesOrGambling | exemptProsumer
deriving DecidableEq, Repr

set_option linter.unusedVariables false in
/-- **Div 7 Resolution (`Arts. 122(1),(6)-(7), 151, 174(2), 174^1(9)-(10), 180`)**:
    D212 filing is required iff the taxpayer has non-exempt PIT income (`hasOtherTaxableIncome`),
    has a reportable fiscal loss under `Art. 122(1)` (`hasReportableFiscalLossArt122_1`, e.g. real-system
    PFA with 0 receipts and positive deductible expenses, even alongside exempt salary or 0 CASS),
    exercises an `Art. 180`/`182^1` option (`optedArt180Or182_sup1`), OR owes Title V SSC NOT covered
    by a matching final-withholding exemption (`owesSsc && !sscExemptByMatchingWithholding`).
    True inactivity (`false` on all triggers) returns `false`. -/
def isD212FilingRequired (exemptions : List D212PitExemption)
    (hasOtherTaxableIncome : Bool) (hasReportableFiscalLossArt122_1 : Bool)
    (owesSsc : Bool) (sscExemptByMatchingWithholding : Bool)
    (optedArt180Or182_sup1 : Bool) : Bool :=
  hasOtherTaxableIncome || hasReportableFiscalLossArt122_1 ||
    optedArt180Or182_sup1 || (owesSsc && !sscExemptByMatchingWithholding)

/-- Input facts for `Art. 123(1), (1^2), (2), (7), (8)` annual D212 tax settlement. -/
structure Art123SettlementFacts where
  incomeYear : Nat                  -- Legea 239/2025 Art. XIII(2)(b): Art. 123(1^2) 16% applies from 2026
  art118TaxableBaseBani : Nat       -- 10% (Art. 123(1))
  art119NetCapitalGainBani : Nat        -- 16% from 2026 (Art. 123(1^2))
  nonWithheldRentAndIpNetBani : Nat -- 10% (Art. 123(2))
  advanceWithheldArt68_sup2_Bani : Nat  -- Credited (Art. 123(8))
deriving DecidableEq, Repr

structure Art123SettlementResult where
  grossAnnualPitExactBani : Rat
  netSettlementExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 7 Resolution (`Art. 123(1), (1^2), (2), (8)`)**:
    Taxes the `Art. 119` capital gain with the rate of `Art. 123(1^2)` for the income year, read from
    `annualCapitalGainTaxRate` and asked only when a gain is taxed: "cotei de 10%" in the Code of 2025
    (`fiscal_code_dated_articles.json`), 16% from income of 2026 (`Legea 239/2025 Art. XII pct. 16`).
    A year before the schedule starts is blocked with `beforeCoverage`. Credits `Art. 68^2` advances. -/
def evalArt123Settlement (f : Art123SettlementFacts) : Verdict Art123SettlementResult :=
  if f.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let capitalGainPit : Verdict Rat :=
      if 0 < f.art119NetCapitalGainBani then
        (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd f.incomeYear 1 1)).map
          (applyRateRat · (f.art119NetCapitalGainBani : Rat))
      else .value 0
    capitalGainPit.map fun capitalGainPit =>
      let grossPit :=
        applyRateRat pitStandardRate (f.art118TaxableBaseBani : Rat) +
        capitalGainPit +
        applyRateRat pitStandardRate (f.nonWithheldRentAndIpNetBani : Rat)
      {
        grossAnnualPitExactBani := grossPit
        netSettlementExactBani := grossPit - (f.advanceWithheldArt68_sup2_Bani : Rat)
      }

/-- `Art. 123^1(1)-(2),(5),(9)-(10)` & `OPANAF 103/2025`: Redirection beneficiary type.
    ANAF `Art. 25(4^1)` registry check applies strictly to nonprofit entities & religious units, NOT to private scholarships.
    Private scholarships require documented eligible expenditure (`documentedPaidBani`) capped at the 3.5% ceiling and take
    priority when sharing the same ceiling with a registered nonprofit/religious unit. -/
inductive RedirectionBeneficiaryKind where
  | nonprofitOrReligiousUnit
  | privateScholarship (documentedPaidBani : Option Nat) (alsoRedirectRemainderToRegisteredNonprofit : Bool)
deriving DecidableEq, Repr

/-- Input facts for **Div 7 Resolution (`Art. 123^1(1)-(10)`)** 3.5% NGO/cult/scholarship redirection. -/
structure Art123s1RedirectionFacts where
  isSalaryOrAssimilatedArt78_82 : Bool
  beneficiaryType : RedirectionBeneficiaryKind
  annualSalaryPitBani : Nat
  coveredPeriodSalaryPitBani : Option Nat -- Art. 123^1(6)-(7): actual salary PIT covered by written employer agreement; required when viaEmployerWithholdingOption = true
  requestedRateBps : Option Nat           -- OPANAF 103/2025 pct. 13(a)-(b) & D230 v1.0.9 (2-decimal pct, 0..350 bps = 0.00%..3.50%): `none` = blank (uses 350 bps cap on filed Form 230, blocked on employer option); `some 0` = explicit 0.00%
  durationYears : Nat
  beneficiaryInAnafRegistryAtPayment : Bool
  alreadyRedirectedSamePeriodSource : Bool
  filingDay : Day
  incomeYear : Nat
  form230FirstIncomeYear : Option Nat     -- Art. 123^1(3) & OPANAF 103/2025 pct. 9: first reporting year of Form 230 request; required when viaEmployerWithholdingOption = false
  viaEmployerWithholdingOption : Bool
  hasWrittenEmployerAgreement : Bool      -- Art. 123^1(6): required when viaEmployerWithholdingOption = true
deriving DecidableEq, Repr

structure Art123s1RedirectionResult where
  permitted : Bool
  scholarshipReimbursedExactBani : Rat
  nonprofitRedirectedExactBani : Rat
  redirectedAmountExactBani : Rat
  mustRefuseUnregistered : Bool
  forfeitedLateFiling : Bool
deriving DecidableEq, Repr

private def allocateArt123s1Ceiling (btype : RedirectionBeneficiaryKind)
    (inRegistry : Bool) (maxLegalCap requestedNgoAmt : Rat) : Verdict Art123s1RedirectionResult :=
  match btype with
  | .nonprofitOrReligiousUnit =>
      if !inRegistry then
        .value {
          permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
          redirectedAmountExactBani := 0, mustRefuseUnregistered := true, forfeitedLateFiling := false
        }
      else
        let ngo := RatUtil.minRat requestedNgoAmt maxLegalCap
        .value {
          permitted := true, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := ngo
          redirectedAmountExactBani := ngo, mustRefuseUnregistered := false, forfeitedLateFiling := false
        }
  | .privateScholarship none _ =>
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12302)
  | .privateScholarship (some docPaid) alsoNgo =>
      let schol := RatUtil.minRat maxLegalCap (docPaid : Rat)
      let ngo := if alsoNgo && inRegistry then RatUtil.minRat requestedNgoAmt (maxLegalCap - schol) else 0
      .value {
        permitted := true
        scholarshipReimbursedExactBani := schol
        nonprofitRedirectedExactBani := ngo
        redirectedAmountExactBani := schol + ngo
        mustRefuseUnregistered := alsoNgo && !inRegistry
        forfeitedLateFiling := false
      }

/-- **Div 7 Resolution (`Art. 123^1(1)-(10)`, `CPF Art. 75`, `CPC Art. 181(2)` & `OPANAF 103/2025`)**: Full 3.5% redirection engine enforcing:
    - `Art. 78(6)/82(6)` salary scope, `1..2` yrs duration, no duplicate redirection;
    - `OPANAF 103/2025` pct. 13(a)-(b) & D230 v1.0.9: on an already-filed single-entity Form 230, blank (`none`) or `> 350 bps` (`3.50%`) uses the
      statutory `350 bps` ceiling while `some r` (`r ≤ 350`) uses `r` (including explicit `some 0`); employer withholding still
      validates `some r` with `r ≤ 350` and blocks `none` or `> 350 bps`;
    - `OPANAF 103/2025` pct. 12(2)-(3), 13 & Form 230 instructions 7.2.5-7.2.7: separates the statutory `3.5%` combined
      cap (`maxLegalCap`) from the requested NGO transfer (`requestedNgoAmt`), reimbursing documented scholarship expenditure
      up to `maxLegalCap` first and allocating `min requestedNgoAmt (maxLegalCap - schol)` to a registered nonprofit;
    - ANAF `Art. 25(4^1)` registry refusal strictly for nonprofit entities & religious units (NOT private scholarships);
    - Non-employer Form 230 (`(3)`, `Art. 122(3)`, `CPF Art. 75`, `CPC Art. 181(2)` & `OPANAF 103/2025` pct. 9, section II.2,
      instructions 7.1-7.2.1): binds request to `form230FirstIncomeYear`, rolls May 25 to the next working day via
      `CpfBridge.evalNextWorkingDayVerdict` (blocking outside the `2025..2032` holiday calendar), enforces active window
      `firstYr ≤ incomeYear < firstYr + durationYears`, and carries ONLY the registered NGO election (never year-1
      scholarship) into year 2 (`firstYr < incomeYear`);
    - Employer monthly withholding (`(6)-(8)`): written employer agreement, covered tax-year window, and actual
      `coveredPeriodSalaryPitBani ≤ annualSalaryPitBani`. -/
def evalArt123s1RedirectionOnCoveredYear (f : Art123s1RedirectionFacts) : Verdict Art123s1RedirectionResult :=
  let zeroRes (unreg late : Bool) : Art123s1RedirectionResult := {
    permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
    redirectedAmountExactBani := 0, mustRefuseUnregistered := unreg, forfeitedLateFiling := late
  }
  let effectiveNgoRateOpt : Option Nat :=
    if f.viaEmployerWithholdingOption then
      match f.requestedRateBps with
      | some r => if r ≤ 350 then some r else none
      | none => none
    else
      match f.requestedRateBps with
      | none => some 350
      | some r => some (min r 350)
  match effectiveNgoRateOpt with
  | none =>
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12301)
  | some effNgoRate =>
      if f.durationYears == 0 || 2 < f.durationYears then
        .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12303)
      else if f.alreadyRedirectedSamePeriodSource then
        .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12308)
      else if !f.isSalaryOrAssimilatedArt78_82 then
        .value (zeroRes false false)
      else if f.beneficiaryType == .nonprofitOrReligiousUnit && !f.beneficiaryInAnafRegistryAtPayment then
        .value (zeroRes true false)
      else if f.viaEmployerWithholdingOption then
        if !f.hasWrittenEmployerAgreement then
          .value (zeroRes false false)
        else
          let (optYear, _, _) := Core.dayToYmd f.filingDay
          let incYear : Int := (f.incomeYear : Int)
          if incYear < optYear || optYear + (f.durationYears : Int) ≤ incYear then
            .value (zeroRes false true)
          else match f.coveredPeriodSalaryPitBani with
            | none =>
                .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12307)
            | some covPit =>
                if f.annualSalaryPitBani < covPit then
                  .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12307)
                else
                  let maxLegalCap : Rat := ((covPit : Rat) * 35) / 1000
                  let requestedNgoAmt : Rat := ((covPit : Rat) * (effNgoRate : Rat)) / 10000
                  allocateArt123s1Ceiling f.beneficiaryType f.beneficiaryInAnafRegistryAtPayment maxLegalCap requestedNgoAmt
      else match f.form230FirstIncomeYear with
        | none =>
            .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12303)
        | some firstYr =>
            Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (d212DeadlineDay firstYr)) fun effectiveDeadline =>
              let firstYrStart : Day := ymd (firstYr + 1 : Int) 1 1
              if f.filingDay < firstYrStart || effectiveDeadline < f.filingDay then
                .value (zeroRes false true)
              else if f.incomeYear < firstYr || firstYr + f.durationYears ≤ f.incomeYear then
                .value (zeroRes false true)
              else
                let maxLegalCap : Rat := ((f.annualSalaryPitBani : Rat) * 35) / 1000
                let requestedNgoAmt : Rat := ((f.annualSalaryPitBani : Rat) * (effNgoRate : Rat)) / 10000
                if firstYr < f.incomeYear then
                  match f.beneficiaryType with
                  | .nonprofitOrReligiousUnit =>
                      allocateArt123s1Ceiling .nonprofitOrReligiousUnit f.beneficiaryInAnafRegistryAtPayment maxLegalCap requestedNgoAmt
                  | .privateScholarship _ true =>
                      allocateArt123s1Ceiling .nonprofitOrReligiousUnit f.beneficiaryInAnafRegistryAtPayment maxLegalCap requestedNgoAmt
                  | .privateScholarship _ false =>
                      .value (zeroRes false false)
                else
                  allocateArt123s1Ceiling f.beneficiaryType f.beneficiaryInAnafRegistryAtPayment maxLegalCap requestedNgoAmt

/-- Public rule of `evalArt123s1RedirectionOnCoveredYear`. When the income year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt123s1Redirection (f : Art123s1RedirectionFacts) : Verdict Art123s1RedirectionResult :=
  if f.incomeYear < firstCoveredIncomeYear then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt123s1RedirectionOnCoveredYear f

/-- `Art. 124`: Co-ownership net allocation (recorded share `num/den` or equal `1/n`),
    rejecting `coOwnerCount == 0` even when an explicit fractional share is provided! -/
def evalArt124CoOwnerShare (totalNetExactBani : Rat) (knownShare : Option (Nat × Nat))
    (coOwnerCount : Nat) : Verdict Rat :=
  if coOwnerCount == 0 then
    .blocked (.conflict BlockId.conflictArt124InvalidShareOrOwners 12400)
  else match knownShare with
    | some (num, den) =>
        if den == 0 || den < num then
          .blocked (.conflict BlockId.conflictArt124InvalidShareOrOwners 12400)
        else
          .value ((totalNetExactBani * (num : Rat)) / (den : Rat))
    | none =>
        .value (totalNetExactBani / (coOwnerCount : Rat))

inductive AssocPartnerKind where
  | individualsOnlyRealSystem
  | withCitLegalPersonTitleII
  | withMicroLegalPersonTitleIII
  | normOrFlatIndividualsArt125_10
deriving DecidableEq, Repr

structure Art125AssocResult where
  allocatedNetOrLossExactBani : Rat
  taxWithheldFinalByLegalPerson : Bool
  individualHasTitleIVObligations : Bool
  lossesCarryforwardInTitleIV : Bool
  annualDistributionDeadline : Day
deriving DecidableEq, Repr

/-- `Art. 125(4)-(10)`: Association without legal personality distribution & last-day-of-February deadline. -/
def evalArt125AssociationOnCoveredYear (incomeYear : Nat) (partnerType : AssocPartnerKind)
    (assocNetExactBani : Rat) (shareNum shareDen : Nat) : Verdict Art125AssocResult :=
  if shareDen == 0 || shareDen < shareNum then
    .blocked (.conflict BlockId.conflictArt125InvalidShare 12505)
  else
    let nextYear : Int := ((incomeYear + 1 : Nat) : Int)
    let febEnd : Day := ymd nextYear 2 (daysInMonth nextYear 2)
    let alloc : Rat := (assocNetExactBani * (shareNum : Rat)) / (shareDen : Rat)
    match partnerType with
    | .individualsOnlyRealSystem =>
        .value {
          allocatedNetOrLossExactBani := alloc, taxWithheldFinalByLegalPerson := false
          individualHasTitleIVObligations := true, lossesCarryforwardInTitleIV := true
          annualDistributionDeadline := febEnd
        }
    | .withCitLegalPersonTitleII | .withMicroLegalPersonTitleIII =>
        .value {
          allocatedNetOrLossExactBani := alloc, taxWithheldFinalByLegalPerson := true
          individualHasTitleIVObligations := false, lossesCarryforwardInTitleIV := false
          annualDistributionDeadline := febEnd
        }
    | .normOrFlatIndividualsArt125_10 =>
        .value {
          allocatedNetOrLossExactBani := 0, taxWithheldFinalByLegalPerson := false
          individualHasTitleIVObligations := true, lossesCarryforwardInTitleIV := false
          annualDistributionDeadline := febEnd
        }

/-- Public rule of `evalArt125AssociationOnCoveredYear`. When the income year is before 2025,
    the first year of the stored law text, it is blocked with `beforeCoverage`. -/
def evalArt125Association (incomeYear : Nat) (partnerType : AssocPartnerKind)
    (assocNetExactBani : Rat) (shareNum shareDen : Nat) : Verdict Art125AssocResult :=
  if incomeYear < firstCoveredIncomeYear then .blocked (.beforeCoverage firstCoveredDay)
  else evalArt125AssociationOnCoveredYear incomeYear partnerType assocNetExactBani shareNum shareDen

/-!
## 7. Non-Residents & Foreign-Source Income (`Arts. 126, 128, 129, 130, 131`)
-/

/-- Output of `Art. 126(1)-(2)`, `Art. 118(2),(2^2)-(2^4),(4)`, `Art. 123(1)` non-resident PE PFA calculation. -/
structure Art126PermanentEstablishmentPfaResult where
  annualNetBeforeLossExactBani : Rat
  recalculatedNetAfterLossExactBani : Rat
  taxableBaseAfterSscExactBani : Rat
  pit10ExactBani : Rat
deriving DecidableEq, Repr

/-- `Art. 126(1)-(2)`, `Art. 118(2),(2^2)-(2^4),(4)`, `Art. 123(1)`: Non-resident PE PFA net income,
    usable prior loss carry-forward, deductible CAS & regular `Art. 174(1)` CASS applied AFTER losses
    via `art118TaxableBaseAfterSsc`, and 10% PIT on the final annual taxable base. -/
def evalArt126NonResidentPermanentEstablishmentPfa (permanentEstablishmentGrossBani permanentEstablishmentDeductibleBani usablePriorLossCarryforwardBani
    deductibleCasBani deductibleCassArt174_1Bani : Nat) : Art126PermanentEstablishmentPfaResult :=
  let net : Rat := (permanentEstablishmentGrossBani : Rat) - (permanentEstablishmentDeductibleBani : Rat)
  let netPos : Rat := RatUtil.clampNonneg net
  let lossUsed : Rat := RatUtil.minRat netPos (usablePriorLossCarryforwardBani : Rat)
  let recalcNet : Rat := netPos - lossUsed
  let taxableBase : Rat :=
    art118TaxableBaseAfterSsc recalcNet (deductibleCasBani : Rat) (deductibleCassArt174_1Bani : Rat)
  { annualNetBeforeLossExactBani := net
    recalculatedNetAfterLossExactBani := recalcNet
    taxableBaseAfterSscExactBani := taxableBase
    pit10ExactBani := art64StandardPit taxableBase }

structure Art128EuEeaFacts where
  isEuMemberResident : Bool
  isEeaNonEuResident : Bool
  hasRoInfoExchangeInstrument : Bool
  hasJustifyingDocuments : Bool
  alreadyDeductedInHomeState : Bool
deriving DecidableEq, Repr

/-- `Art. 128(1)-(3)`: EU/EEA non-resident eligibility for Romanian resident deductions. -/
def evalArt128EuEeaDeductionEligibility (f : Art128EuEeaFacts) : Bool :=
  (f.isEuMemberResident || (f.isEeaNonEuResident && f.hasRoInfoExchangeInstrument)) &&
  f.hasJustifyingDocuments && !f.alreadyDeductedInHomeState

/-- `Art. 110(2), (2^2), (4)(b)`: Gambling game classification per payout. -/
inductive GamblingKind110 where
  | ordinary               -- Art. 110(2): 4% up to 10,000 lei; 400 + 20% to 66,750 lei; 11,750 + 40% above
  | casinoPokerSlotScratch -- Art. 110(2^2),(4)(b): casinos, poker clubs, slot machines, scratch tickets (exempt <= 66,750 lei; scale - 11,750 lei above)
deriving DecidableEq, Repr

/-- Non-resident RO-source income category governing `Art. 129(2)` & `Art. 223(2)(g,i)` source rules. -/
inductive NonResidentIncomeCategory where
  | gamblingArt110 (kind : Option GamblingKind110) -- none blocks because Art. 110(2) vs (2^2)/(4)(b) differs!
  | realEstateOver3YrArt111                        -- Art. 111(1)(b): 1% of transaction value held > 3 years
  | realEstateUpTo3YrArt111                        -- Art. 111(1)(a): 3% of transaction value held <= 3 years
  | rentalGrossArt84                               -- Art. 84(3): 20% flat deduction then 10% PIT (= 8% gross)
  | ordinary10Pct                                  -- Standard 10% Title IV category rate
deriving DecidableEq, Repr

structure Art129OtherNonResResult where
  finalPitExactBani : Rat
  mustSelfDeclareAndPay : Bool
deriving DecidableEq, Repr

/-- `Art. 110(2)`: Dated ordinary gambling progressive withholding scale (`3%/20%/40%` through 31 July 2025;
    `4%/20%/40%` from 1 August 2025 under `Legea nr. 141/2025 Art. II pct. 8, Art. VII(1)(b)`).
    A payment day before stored coverage blocks with `.beforeCoverage`. -/
def art110OrdinaryGamblingTax (payDay : Day) (grossBani : Nat) : Verdict Rat :=
  (RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate.eval payDay).bind fun tier1Rate =>
  (RoFiscal.Parameters.Investment.gamblingSecondBracketBaseAmount.eval payDay).bind fun (tier2Base : Nat) =>
  (RoFiscal.Parameters.Investment.gamblingThirdBracketBaseAmount.eval payDay).map fun (tier3Base : Nat) =>
    let base : Rat := (grossBani : Rat)
    let tier1Max : Nat := 1000000    -- 10,000 lei in bani
    let tier2Max : Nat := 6675000    -- 66,750 lei in bani
    if grossBani ≤ tier1Max then
      applyRateRat tier1Rate base
    else if grossBani ≤ tier2Max then
      (tier2Base : Rat) + applyRateRat gamblingTier2Rate ((grossBani - tier1Max : Nat) : Rat)
    else
      (tier3Base : Rat) + applyRateRat gamblingTier3Rate ((grossBani - tier2Max : Nat) : Rat)

/-- `Arts. 129(1)-(3), 223(2)(g,i), 110(2),(2^2),(4)(b), 111(1), 84(3)`: Applies specific Title IV source rules
    per category BEFORE finality, using the dated `Art. 110(2)` barem in force on `payDay`:
    - Any payment day before stored coverage blocks with `.beforeCoverage`.
    - Ordinary gambling (`Art. 110(2)`): dated `3%/4% / 20% / 40%` progressive scale.
    - Casino/poker-club/slot/scratch (`Art. 110(2^2),(4)(b)`): `0` up to `66,750 lei` (`6,675,000 bani`) inclusive;
      above `66,750 lei`, dated `Art. 110(2)` scale minus the dated third-bracket base amount.
    - Unknown gambling kind (`none`): blocks `.conflict 11004` rather than guessing!
    - Real estate `1% / 3%`, rental `8%`, ordinary `10%`. -/
def evalArt129OtherNonResident (payDay : Day) (category : NonResidentIncomeCategory)
    (grossOrTaxableBaseBani : Nat) (withheldAtSource : Bool) : Verdict Art129OtherNonResResult :=
  let coveredFrom := RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate.earliest.first
  if payDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else
    let base : Rat := (grossOrTaxableBaseBani : Rat)
    match category with
    | .gamblingArt110 none =>
        .blocked (.conflict BlockId.conflictArt110UnknownGamblingKind 11004)
    | .gamblingArt110 (some .ordinary) =>
        (art110OrdinaryGamblingTax payDay grossOrTaxableBaseBani).map fun pit =>
          { finalPitExactBani := pit, mustSelfDeclareAndPay := !withheldAtSource }
    | .gamblingArt110 (some .casinoPokerSlotScratch) =>
        let exemptLimit : Nat := 6675000   -- 66,750 lei inclusive (Art. 110(4)(b))
        if grossOrTaxableBaseBani ≤ exemptLimit then
          .value { finalPitExactBani := 0, mustSelfDeclareAndPay := false }
        else
          (art110OrdinaryGamblingTax payDay grossOrTaxableBaseBani).bind fun grossTax =>
          (RoFiscal.Parameters.Investment.gamblingThirdBracketBaseAmount.eval payDay).map fun (tier3Base : Nat) =>
            { finalPitExactBani := grossTax - (tier3Base : Rat), mustSelfDeclareAndPay := !withheldAtSource }
    | .realEstateOver3YrArt111 =>
        .value { finalPitExactBani := applyRateRat realEstateOver3YrRate base, mustSelfDeclareAndPay := !withheldAtSource }
    | .realEstateUpTo3YrArt111 =>
        .value { finalPitExactBani := applyRateRat realEstateUpTo3YrRate base, mustSelfDeclareAndPay := !withheldAtSource }
    | .rentalGrossArt84 =>
        let net := base - applyRateRat evalRentalFlatDeductionRate base
        .value { finalPitExactBani := applyRateRat pitStandardRate net, mustSelfDeclareAndPay := !withheldAtSource }
    | .ordinary10Pct =>
        .value { finalPitExactBani := applyRateRat pitStandardRate base, mustSelfDeclareAndPay := !withheldAtSource }

/-- Single foreign private/occupational pension fund lump-sum payout (`Arts. 100(2),(4)` & `130(2)`). -/
structure ForeignPensionFundLumpSum where
  grossBani : Nat
  documentedNetContributionsBani : Nat
  deductibleCassBani : Nat
deriving DecidableEq, Repr

/-- Foreign pension taxation mode under `Arts. 130(2)-(2^2)` & `100(1)-(2),(4)`. -/
inductive ForeignPensionMode where
  | standardOrUndocumented (annualGrossBani : Nat) (pensionMonths : Nat) (annualCassBani : Nat)
  | comparablePrivateLumpSum (funds : List ForeignPensionFundLumpSum)
deriving DecidableEq, Repr

/-- **Div 8 Resolution (`Arts. 130(2)-(2^2), 100(1)-(2),(4)`)**: Foreign pension 10% PIT:
    - Standard / undocumented private pensions (`(2^1)-(2^2)`): deducts `months * monthlyExemptArt100`
      and annual CASS (rejecting `months > 12` or `annualGross > 0 ∧ months == 0`).
    - Comparable private/occupational lump sums (`(2)` + `Art. 100(2),(4)`): applies the single
      `monthlyExemptArt100Bani` exemption SEPARATELY per fund (rejecting empty fund list!), so unused
      allowance or net contribution excess from one fund NEVER offsets another fund! -/
def evalArt130ForeignPensionPit (monthlyExemptArt100Bani : Nat)
    (foreignPensionMode : ForeignPensionMode) : Verdict Rat :=
  match foreignPensionMode with
  | .standardOrUndocumented annualGrossBani pensionMonths annualCassBani =>
      if 12 < pensionMonths || (0 < annualGrossBani && pensionMonths == 0) then
        .blocked (.conflict BlockId.conflictArt130InvalidMonths 130021)
      else
        let exempt := ((pensionMonths * monthlyExemptArt100Bani : Nat) : Rat)
        let base := RatUtil.clampNonneg ((annualGrossBani : Rat) - exempt - (annualCassBani : Rat))
        .value (applyRateRat pitStandardRate base)
  | .comparablePrivateLumpSum funds =>
      if funds.isEmpty then
        .blocked (.conflict BlockId.conflictArt130InvalidMonths 130021)
      else
        let perFundPit (fund : ForeignPensionFundLumpSum) : Rat :=
          let gainAboveContrib := RatUtil.clampNonneg ((fund.grossBani : Rat) - (fund.documentedNetContributionsBani : Rat))
          let base := RatUtil.clampNonneg (gainAboveContrib - (monthlyExemptArt100Bani : Rat) - (fund.deductibleCassBani : Rat))
          applyRateRat pitStandardRate base
        .value (RatUtil.sumRat (funds.map perFundPit))

/-- Input facts for **Div 8 Resolution (`Art. 131(1)-(6)`)** per-country & per-kind foreign tax relief. -/
structure Art131ForeignReliefFacts where
  countryId : Nat
  incomeKindId : Nat
  method : TreatyReliefMethod
  incomeInArt61Category : Bool
  hasProofForeignTaxPaid : Bool
  proofMatchesIncomePeriodAndYear : Option Bool -- Art. 131(1),(4): binds proof to same income, period & payment year
  foreignIncomeTaxableRoBani : Nat
  roTaxRateOnCategory : Rate
  foreignTaxPaidRonBani : Option Nat

structure Art131ForeignReliefResult where
  roTaxBeforeReliefExactBani : Rat
  foreignTaxCreditAllowedExactBani : Rat
  exemptedRoTaxExactBani : Rat
  netRoTaxPayableExactBani : Rat
  mustDeclareInD212 : Bool
deriving DecidableEq, Repr

/-- **Div 8 Resolution (`Art. 131(1)-(6)`)**: Enforces ALL cumulative conditions of verbatim
    `Art. 131(1),(3),(4)` (`treatyApplies`, `hasProofForeignTaxPaid`, `incomeInArt61Category`, AND
    `proofMatchesIncomePeriodAndYear` blocking if `none` and denying relief if `some false`),
    capping credit at `roTaxBeforeReliefExactBani`. -/
def evalArt131ForeignRelief (f : Art131ForeignReliefFacts) : Verdict Art131ForeignReliefResult :=
  let roTax := applyRateRat f.roTaxRateOnCategory (f.foreignIncomeTaxableRoBani : Rat)
  match f.method with
  | .noTreatyInForce =>
      .value {
        roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
        exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax, mustDeclareInD212 := true
      }
  | .exemptionMethod =>
      if !f.incomeInArt61Category || !f.hasProofForeignTaxPaid then
        .value {
          roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
          exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax, mustDeclareInD212 := true
        }
      else match f.proofMatchesIncomePeriodAndYear with
        | none => .blocked (.missing [.inputFact "f_proof_matches_income_period_and_year" []])
        | some false =>
            .value {
              roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
              exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax, mustDeclareInD212 := true
            }
        | some true =>
            .value {
              roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
              exemptedRoTaxExactBani := roTax, netRoTaxPayableExactBani := 0, mustDeclareInD212 := true
            }
  | .creditMethod =>
      if !f.incomeInArt61Category || !f.hasProofForeignTaxPaid then
        .value {
          roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
          exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax, mustDeclareInD212 := true
        }
      else match f.proofMatchesIncomePeriodAndYear with
        | none => .blocked (.missing [.inputFact "f_proof_matches_income_period_and_year" []])
        | some false =>
            .value {
              roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := 0
              exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax, mustDeclareInD212 := true
            }
        | some true =>
            match f.foreignTaxPaidRonBani with
            | none => .blocked (.missing [.inputFact "f_foreign_tax_paid_ron_lei" []])
            | some paidRon =>
                let credit := RatUtil.minRat (paidRon : Rat) roTax
                .value {
                  roTaxBeforeReliefExactBani := roTax, foreignTaxCreditAllowedExactBani := credit
                  exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := roTax - credit, mustDeclareInD212 := true
                }

private def missingArt131ProofFacts (idx : Nat) : List Art131ForeignReliefFacts → List FactKey
  | [] => []
  | x :: xs =>
      let rowMissing : List FactKey :=
        if !x.incomeInArt61Category || !x.hasProofForeignTaxPaid then []
        else match x.method with
          | .noTreatyInForce => []
          | .exemptionMethod | .creditMethod =>
              if x.proofMatchesIncomePeriodAndYear.isNone then
                [.inputFact "items_proof_matches_income_period_and_year" [idx]]
              else []
      rowMissing ++ missingArt131ProofFacts (idx + 1) xs

private def missingArt131PaidFacts (idx : Nat) : List Art131ForeignReliefFacts → List FactKey
  | [] => []
  | x :: xs =>
      let rowMissing : List FactKey :=
        if !x.incomeInArt61Category || !x.hasProofForeignTaxPaid then []
        else match x.method with
          | .noTreatyInForce | .exemptionMethod => []
          | .creditMethod =>
              if x.proofMatchesIncomePeriodAndYear == some true && x.foreignTaxPaidRonBani.isNone then
                [.inputFact "items_foreign_tax_paid_ron_lei" [idx]]
              else []
      rowMissing ++ missingArt131PaidFacts (idx + 1) xs

private def missingArt131PortfolioFacts (items : List Art131ForeignReliefFacts) : List FactKey :=
  let proofMissing := missingArt131ProofFacts 0 items
  if !proofMissing.isEmpty then proofMissing else missingArt131PaidFacts 0 items

private def sumArt131Items : List Art131ForeignReliefFacts → Verdict Rat
  | [] => .value 0
  | x :: xs =>
      Core.Verdict.bind (evalArt131ForeignRelief x) fun rx =>
        Core.Verdict.bind (sumArt131Items xs) fun rest =>
          .value (rx.netRoTaxPayableExactBani + rest)

/-- **Div 8 Resolution (`Art. 131(4)`)**: Portfolio-level foreign tax relief enforcing unique
    `(countryId, incomeKindId)` keys across all declared foreign income items, and reporting
    row-indexed missing evidence only for rows whose relief calculation actually uses it. -/
def evalArt131ForeignReliefPortfolio (items : List Art131ForeignReliefFacts) : Verdict Rat :=
  let keys := items.map fun x => (x.countryId, x.incomeKindId)
  if !uniqueKeys keys then
    .blocked (.conflict BlockId.conflictArt131DuplicateCountryKind 13104)
  else
    let missing := missingArt131PortfolioFacts items
    if !missing.isEmpty then .blocked (.missing missing)
    else sumArt131Items items

/-!
## 8. Title V Social Contributions Residual
    (`Arts. 135^1, 136, 137, 138, 148, 150, 151, 153, 156, 170, 174, 174^1, 180, 182^1, 216, 218, 220^8`)
-/

/-- **Div 9 Resolution (`Art. 136`)**: CAS contributor status checking foreign EU/EEA/bilateral
    social-security coverage FIRST (foreign coverage overrides Romanian domicile!), then `lit. a)` RO
    domicile/residence and `lit. b)` coordination excluding digital nomads present `≤ 183` days in 12 months. -/
def isArt136CasContributor (coveredByForeignEuOrBilateralSsc : Bool)
    (domicileOrResidenceInRo euOrBilateralCoordinationRo digitalNomad : Bool)
    (daysInRo12m : Nat) : Bool :=
  if coveredByForeignEuOrBilateralSsc then false
  else
    domicileOrResidenceInRo ||
      (euOrBilateralCoordinationRo && !(digitalNomad && decide (daysInRo12m ≤ 183)))

/-- Input facts for `Arts. 136, 137, 150` CAS obligation check (source-by-source under `lit. b)` & `lit. b^1)`). -/
structure CasObligationFacts where
  coveredByForeignEuOrBilateralSsc : Bool    -- Art. 136 chapeau: foreign EU/bilateral coverage overrides RO domicile!
  domicileOrResidenceInRo : Bool
  euOrBilateralCoordinationRo : Bool
  isDigitalNomad : Bool
  daysInRo12m : Nat
  hasProsumerUnder27kWNonOug44Income : Bool  -- Art. 137(1)(b): excluded electricity sales ONLY
  hasNonProsumerIndependentIncome : Bool     -- Art. 137(1)(b): separate consulting/PFA/sports independent income remains taxable!
  hasOrdinaryIpIncome : Bool                 -- Art. 137(1)(b^1): ordinary IP income (independent of prosumer exclusion!)
  hasArt72_3IpSpecialIncome : Bool           -- Art. 137(1)(b^1): excluded heirs/resale/private-copy IP ONLY
  isOwnPensionSystemOrPensioner : Bool       -- Art. 150(1): exempt on BOTH lit. b) and lit. b^1)
  isSalariedIndividual : Bool                -- Art. 150(2): exempt on IP ONLY (independent activity remains taxable!)
  isArt60PitExempt : Bool                    -- Art. 137(2): does NOT waive CAS!
deriving DecidableEq, Repr

/-- **Div 9 Resolution (`Arts. 136, 137, 150`)**: Complete source-by-source CAS obligation check.
    Foreign coverage overrides domicile; own-pension/pensioner exempts both sources; prosumer exclusion
    applies ONLY to electricity sales; `Art. 72(3)` and `Art. 150(2)` salary exemptions apply ONLY to IP! -/
def isCasObligated (f : CasObligationFacts) : Bool :=
  if !isArt136CasContributor f.coveredByForeignEuOrBilateralSsc f.domicileOrResidenceInRo
        f.euOrBilateralCoordinationRo f.isDigitalNomad f.daysInRo12m then false
  else if f.isOwnPensionSystemOrPensioner then false
  else
    let hasTaxableIndependent := f.hasNonProsumerIndependentIncome
    let hasTaxableIp := f.hasOrdinaryIpIncome && !f.isSalariedIndividual
    hasTaxableIndependent || hasTaxableIp

/-- `Art. 151(6)` & `Arts. 136, 137, 150`: Single-payer sports/IP CAS withholding trigger (`≥ 12 * Jan 1 MW`),
    gated on CAS obligation for that contract (`casObligatedOnContract = false` for salaried IP, pensioners,
    foreign-covered individuals, or `Art. 72(3)` special IP -> returns `false`). -/
def art151SinglePayerWithholdsCasAtJanuaryWage (estimatedFromSinglePayerBani jan1MinimumWageBani : Nat)
    (casObligatedOnContract : Bool) : Bool :=
  casObligatedOnContract && decide (12 * jan1MinimumWageBani ≤ estimatedFromSinglePayerBani)

/-- The same trigger
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt151SinglePayerWithholdsCas (incomeYear estimatedFromSinglePayerBani : Nat) (jan1MinimumWageBani : Option Nat)
    (casObligatedOnContract : Bool) : Verdict Bool :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani incomeYear jan1MinimumWageBani).map fun wage =>
    art151SinglePayerWithholdsCasAtJanuaryWage estimatedFromSinglePayerBani wage casObligatedOnContract

/-- Input facts for **Div 9 Resolution (`Arts. 148 & 151`)** annual CAS computation. -/
structure Art151CasFacts where
  incomeYear : Nat
  casObligated : Bool
  jan1MinimumWageBani : Option Nat
  cumulatedRealizedIncomeBani : Nat
  chosenBaseBani : Nat
  optsVoluntaryBelow12MinimumWage : Bool          -- Art. 148(4): voluntary opt-in at >= 12 MW
  midYearExemptionMonths : Option Nat    -- Art. 151(3): 0..12 months before Art. 150 exemption (only when casObligated)
  casWithheldByPayersBani : Nat          -- Art. 151(6)-(9)
  casPaidAlreadyBani : Nat               -- Art. 151(4),(13): advance/voluntary payments already made by taxpayer
deriving DecidableEq, Repr

structure Art151CasResult where
  applicableMinFloorBani : Nat
  effectiveBaseExactBani : Rat
  annualCasDueExactBani : Rat
  additionalD212PayableExactBani : Rat
  priorPaymentsNonRefundable : Bool
deriving DecidableEq, Repr

/-- **Div 9 Resolution (`Arts. 148(1)-(4)` & `151(1)-(13)`)**:
    - Checks `!f.casObligated` FIRST so absent nexus yields `0` CAS even if `midYearExemptionMonths` is populated.
    - Supports `Art. 148(4)` voluntary opt-in below 12 MW (blocking if `chosenBase < 12 MW`).
    - Blocks `.conflict 14802` when mandatory `chosenBase < applicableFloor` (no silent clamping!).
    - Computes `additionalD212PayableExactBani = max(0, annualCasDueExactBani - casWithheldByPayersBani - casPaidAlreadyBani)`
      keeping annual liability separate from cash still due, while preserving `Art. 151(4)` non-refundability! -/
def evalArt151CasAtJanuaryWage (jan1MinimumWageBani : Nat) (f : Art151CasFacts) :
    Verdict Art151CasResult :=
  let totalAlreadyPaid : Rat := (f.casWithheldByPayersBani : Rat) + (f.casPaidAlreadyBani : Rat)
  if !f.casObligated then
    .value {
      applicableMinFloorBani := 0, effectiveBaseExactBani := 0, annualCasDueExactBani := 0
      additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := f.casPaidAlreadyBani > 0
    }
  else match f.midYearExemptionMonths with
  | some m =>
      if 12 < m then
        .blocked (.conflict BlockId.conflictArt151InvalidMonths 15103)
      else if m == 0 then
        .value {
          applicableMinFloorBani := 0, effectiveBaseExactBani := 0, annualCasDueExactBani := 0
          additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := f.casPaidAlreadyBani > 0
        }
      else
        let floorM : Nat := m * jan1MinimumWageBani
        if f.cumulatedRealizedIncomeBani < floorM then
          .value {
            applicableMinFloorBani := floorM, effectiveBaseExactBani := 0, annualCasDueExactBani := 0
            additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := f.casPaidAlreadyBani > 0
          }
        else if f.chosenBaseBani < floorM then
          .blocked (.conflict BlockId.conflictArt151ChosenBelowMidYearFloor 15103)
        else
          let due := applyRateRat casRate (f.chosenBaseBani : Rat)
          .value {
            applicableMinFloorBani := floorM
            effectiveBaseExactBani := (f.chosenBaseBani : Rat)
            annualCasDueExactBani := due
            additionalD212PayableExactBani := RatUtil.clampNonneg (due - totalAlreadyPaid)
            priorPaymentsNonRefundable := true
          }
  | none =>
      let mw12 : Nat := 12 * jan1MinimumWageBani
      let mw24 : Nat := 24 * jan1MinimumWageBani
      if f.cumulatedRealizedIncomeBani < mw12 then
        if !f.optsVoluntaryBelow12MinimumWage then
          .value {
            applicableMinFloorBani := mw12, effectiveBaseExactBani := 0, annualCasDueExactBani := 0
            additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := f.casPaidAlreadyBani > 0
          }
        else if f.chosenBaseBani < mw12 then
          .blocked (.conflict BlockId.conflictArt148OptInBelow12MinimumWage 14802)
        else
          let due := applyRateRat casRate (f.chosenBaseBani : Rat)
          .value {
            applicableMinFloorBani := mw12
            effectiveBaseExactBani := (f.chosenBaseBani : Rat)
            annualCasDueExactBani := due
            additionalD212PayableExactBani := RatUtil.clampNonneg (due - totalAlreadyPaid)
            priorPaymentsNonRefundable := true
          }
      else
        let reqFloor : Nat := if mw24 ≤ f.cumulatedRealizedIncomeBani then mw24 else mw12
        if f.chosenBaseBani < reqFloor then
          .blocked (.conflict BlockId.conflictArt148ChosenBelowFloor 14802)
        else
          let due := applyRateRat casRate (f.chosenBaseBani : Rat)
          .value {
            applicableMinFloorBani := reqFloor
            effectiveBaseExactBani := (f.chosenBaseBani : Rat)
            annualCasDueExactBani := due
            additionalD212PayableExactBani := RatUtil.clampNonneg (due - totalAlreadyPaid)
            priorPaymentsNonRefundable := false
          }

/-- `Arts. 148 & 151` annual CAS
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt151Cas (f : Art151CasFacts) : Verdict Art151CasResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani).bind
    (evalArt151CasAtJanuaryWage · f)

/-- Input facts for `Art. 153(1)-(2)` CASS taxpayer status. -/
structure Art153CassPayerFacts where
  isRoCitizenDomiciledOrResident : Bool
  isForeignerWithResidencePermit : Bool
  isDigitalNomad : Bool
  daysInRo12m : Nat
  isEuEeaChCitizenOver3Months : Bool
  isEuEeaChFrontierWorkerInRo : Bool
  hasValidForeignHealthInsuranceProof : Bool
deriving DecidableEq, Repr

/-- `Art. 153(1)-(2)`: CASS contributor status (`lit. b)` digital nomad `≤ 183` days; `(2)` foreign insurance). -/
def isArt153CassTaxpayer (f : Art153CassPayerFacts) : Bool :=
  if f.hasValidForeignHealthInsuranceProof then false
  else
    let litB := f.isForeignerWithResidencePermit && !(f.isDigitalNomad && decide (f.daysInRo12m ≤ 183))
    f.isRoCitizenDomiciledOrResident || litB ||
      f.isEuEeaChCitizenOver3Months || f.isEuEeaChFrontierWorkerInRo

/-- Prior-year `Art. 154(1)` CASS exemption category for `Art. 174(8)(a)` top-up waiver. -/
inductive Art154PriorYearExemption where
  | none
  | art154_1_a_ChildOrStudent
  | art154_1_b_YoungFromChildProtectionSystem  -- Art. 154(1)(b): young people up to age 26 from child-protection system
  | art154_1_e_DisabledPerson
  | art154_1_f_OncologyPatient
  | persecutedOrVeteranNotInArt174_8           -- Not in Art. 154(1)(a),(b),(e),(f): does NOT waive Art. 174(6)!
  | otherArt154Exemption                       -- e.g. lit. g), h^1), h^2), i), m), n), p), q), ș): does NOT waive Art. 174(6)!
deriving DecidableEq, Repr

/-- `Art. 174(8)(a)`: ONLY `Art. 154(1)(a), (b), (e), (f)` waive the 6-MW Bucket A top-up. -/
def isArt174_8_aQualifyingExemption : Art154PriorYearExemption → Bool
  | .art154_1_a_ChildOrStudent
  | .art154_1_b_YoungFromChildProtectionSystem
  | .art154_1_e_DisabledPerson
  | .art154_1_f_OncologyPatient => true
  | .none | .persecutedOrVeteranNotInArt174_8 | .otherArt154Exemption => false

/-- Input facts for **Div 10 & Div 11 Resolution (`Art. 170(1)`, `Art. 174(1)-(16)`, `Art. 220^8(7)`)**. -/
structure Art174BucketAFacts where
  incomeYear : Nat
  jan1MinimumWageBani : Option Nat
  pfaNetIncomeBani : Int                   -- Art. 170(1): losses not netted; <= 0 -> 0 base
  sportsGrossBani : Nat                    -- Art. 174(4)-(5)
  sportsCassWithheldBani : Nat             -- Art. 174(10)-(12)
  cassDirectPrepaymentsBani : Nat          -- Art. 174(16): direct CASS payments already made before deadline
  salaryIncomeBani : Nat                   -- Art. 174(7)(a): >= 6 MW waives top-up
  bucketBCassBaseBani : Nat                -- Art. 174(7)(b): >= 6 MW waives top-up
  hasPensionIncome : Bool                  -- Art. 174(7)(c): waives top-up
  prevYearArt154Exemption : Art154PriorYearExemption -- Art. 174(8)(a): ONLY lit. a), b), e), f) waive!
  prevYearOptedArt180 : Bool               -- Art. 174(8)(b): prior-year Art. 180 option waives top-up
  optedArt180SameYear : Bool               -- Art. 174(9): 10% * 6 MW credit & minimum
deriving DecidableEq, Repr

/-- `Art. 174(7)-(8)`: Explicit statutory waiver predicate for the 6-MW minimum top-up difference. -/
def art174TopUpWaived (jan1MinimumWageBani : Nat) (f : Art174BucketAFacts) : Bool :=
  let mw6 := 6 * jan1MinimumWageBani
  decide (mw6 ≤ f.salaryIncomeBani) || decide (mw6 ≤ f.bucketBCassBaseBani) ||
    f.hasPensionIncome || isArt174_8_aQualifyingExemption f.prevYearArt154Exemption ||
    f.prevYearOptedArt180

structure Art174BucketAResult where
  capMultiplierMinimumWage : Nat
  baseBeforeFloorExactBani : Rat
  cassRegularArt174_1ExactBani : Rat
  cassFloorTopUpArt174_6ExactBani : Rat
  totalAnnualCassExactBani : Rat
  sportsExcessCassRefundExactBani : Rat
  sportsRecapturePit10ExactBani : Rat
  netCassPayableD212ExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 10 & Div 11 Resolution (`Art. 170(1)`, `Art. 174(1)-(12)`, `Art. 220^8(1),(7)`)**:
    - The stored text covers income of 2025: `Art. 174` as it stood on 31 December 2025
      (`fiscal_code_dated_articles.json`) differs from the text of 2026 only in the cap of
      `(4), (5), (11)`, "60 de salarii minime brute pe țară". `Art. 174(7)` and `(8) lit. a)` are the
      wording of `Legea 141/2025 Art. II pct. 34-35`, which `Art. VII alin. (1) lit. f)` applies to
      "veniturilor anului 2025". An earlier year is blocked with `.beforeCoverage`.
    - The cap is `ceilingInMinimumWages` wages of 1 January: 60 for income of 2025, 72 from 2026.
    - Fixes SpecA's `Art. 174(9)(b)` bug: when `totalPosBase ≤ 0` AND `optedArt180SameYear = true`,
      `totalAnnualCassExactBani = 10% * 6 MW` (fully credited by `Art. 180` so `netCassPayableD212ExactBani = 0`).
    - Computes `Art. 174(11)-(12)` sports excess CASS refund (`> 72 MW`) and `10%` PIT recapture! -/
def evalArt174BucketACassAtJanuaryWage (jan1MinimumWageBani ceilingInMinimumWages : Nat)
    (f : Art174BucketAFacts) : Verdict Art174BucketAResult :=
  if f.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let mw6 : Rat := ((6 * jan1MinimumWageBani : Nat) : Rat)
    let mwCeiling : Rat := ((ceilingInMinimumWages * jan1MinimumWageBani : Nat) : Rat)
    let floorCass := applyRateRat cassRate mw6
    let maxCapCass := applyRateRat cassRate mwCeiling
    let excessSports := RatUtil.clampNonneg ((f.sportsCassWithheldBani : Rat) - maxCapCass)
    let recapturePit := applyRateRat pitStandardRate excessSports
    let totalPosBase : Rat := RatUtil.clampNonneg (f.pfaNetIncomeBani : Rat) + (f.sportsGrossBani : Rat)
    if totalPosBase ≤ 0 then
      let tot := if f.optedArt180SameYear then floorCass else 0
      .value {
        capMultiplierMinimumWage := ceilingInMinimumWages
        baseBeforeFloorExactBani := 0
        cassRegularArt174_1ExactBani := 0
        cassFloorTopUpArt174_6ExactBani := 0
        totalAnnualCassExactBani := tot
        sportsExcessCassRefundExactBani := excessSports
        sportsRecapturePit10ExactBani := recapturePit
        netCassPayableD212ExactBani := 0
      }
    else
      let cappedBase := RatUtil.minRat totalPosBase mwCeiling
      let regCass := applyRateRat cassRate cappedBase
      let topUp :=
        if cappedBase < mw6 && !art174TopUpWaived jan1MinimumWageBani f && !f.optedArt180SameYear then
          floorCass - regCass
        else 0
      let totalDue :=
        if f.optedArt180SameYear && cappedBase ≤ mw6 then floorCass
        else regCass + topUp
      let creditArt180 := if f.optedArt180SameYear then floorCass else 0
      let netPay := RatUtil.clampNonneg (totalDue - (f.sportsCassWithheldBani : Rat) - creditArt180 - (f.cassDirectPrepaymentsBani : Rat))
      .value {
        capMultiplierMinimumWage := ceilingInMinimumWages
        baseBeforeFloorExactBani := cappedBase
        cassRegularArt174_1ExactBani := regCass
        cassFloorTopUpArt174_6ExactBani := topUp
        totalAnnualCassExactBani := totalDue
        sportsExcessCassRefundExactBani := excessSports
        sportsRecapturePit10ExactBani := recapturePit
        netCassPayableD212ExactBani := netPay
      }

/-- `Art. 174` annual CASS on independent income
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule, and the cap of `Art. 170(1)` for that year, read from
    `cassCeilingInMinimumWages`.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedules start is blocked with `beforeCoverage`. -/
def evalArt174BucketACass (f : Art174BucketAFacts) : Verdict Art174BucketAResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani).bind fun wage =>
    (RoFiscal.Parameters.Income.cassCeilingInMinimumWages.eval (ymd f.incomeYear 1 1)).bind
      (evalArt174BucketACassAtJanuaryWage wage · f)

/-- `Art. 174^1(3)` & `Art. 154(1)(h^1)`: Single-payer Bucket B CASS withholding trigger (`≥ 6 * Jan 1 MW`),
    excluding salaried/pensioner IP income (`isIpAndHasSalaryOrPension = true`). -/
def art174s1SinglePayerWithholdsCassAtJanuaryWage (estimatedNetBani jan1MinimumWageBani : Nat)
    (isIpAndHasSalaryOrPension : Bool) : Bool :=
  !isIpAndHasSalaryOrPension && decide (6 * jan1MinimumWageBani ≤ estimatedNetBani)

/-- The same trigger
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt174s1SinglePayerWithholdsCass (incomeYear estimatedNetBani : Nat) (jan1MinimumWageBani : Option Nat)
    (isIpAndHasSalaryOrPension : Bool) : Verdict Bool :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani incomeYear jan1MinimumWageBani).map fun wage =>
    art174s1SinglePayerWithholdsCassAtJanuaryWage estimatedNetBani wage isIpAndHasSalaryOrPension

structure Art174s1BucketBFacts where
  incomeYear : Nat
  jan1MinimumWageBani : Option Nat
  ipNetIncomeBani : Nat                    -- Art. 155(1)(c): excluded if hasSalaryOrPensionArt154_1_h1
  otherBucketBNetBani : Nat                -- Art. 155(1)(d)-(h): rent, dividends, interest, etc.
  hasSalaryOrPensionArt154_1_h1 : Bool     -- Art. 154(1)(h^1): salaried/pensioner IP exempt from CASS
  cassWithheldByPayersBani : Nat
  cassDirectPrepaymentsBani : Nat          -- Art. 174^1(12) -> Art. 174(16): direct CASS payments made before deadline
  optedArt180SameYear : Bool
  art180AlreadyCreditedInBucketA : Bool
deriving DecidableEq, Repr

structure Art174s1BucketBResult where
  bandMultiplierMinimumWage : Nat
  bucketBCassDueExactBani : Rat
  netCassPayableD212ExactBani : Rat
  exemptFromD212WhenWithheldMatches : Bool
deriving DecidableEq, Repr

/-- **Div 12 Resolution (`Art. 154(1)(h^1)`, `Art. 170(2)-(3)` & `Art. 174^1(1)-(12)`)**:
    Excludes salaried/pensioner IP income from Bucket B CASS base (`Art. 154(1)(h^1)`), computes
    `0 / 6 / 12 / 24 MW` bands, applies payer withholding, non-double-credited `Art. 180` credit, AND
    `Art. 174^1(12)`/`Art. 174(16)` direct CASS prepayments to distinguish declared `bucketBCassDueExactBani`
    from remaining `netCassPayableD212ExactBani`, while requiring D212 whenever `optedArt180SameYear = true`. -/
def evalArt174s1BucketBCassAtJanuaryWage (jan1MinimumWageBani : Nat) (f : Art174s1BucketBFacts) :
    Art174s1BucketBResult :=
  let mw6 := 6 * jan1MinimumWageBani
  let mw12 := 12 * jan1MinimumWageBani
  let mw24 := 24 * jan1MinimumWageBani
  let effectiveIp : Nat := if f.hasSalaryOrPensionArt154_1_h1 then 0 else f.ipNetIncomeBani
  let cumulatedBase : Nat := effectiveIp + f.otherBucketBNetBani
  let bandMult : Nat :=
    if mw24 ≤ cumulatedBase then 24
    else if mw12 ≤ cumulatedBase then 12
    else if mw6 ≤ cumulatedBase then 6
    else 0
  let due := applyRateRat cassRate ((bandMult * jan1MinimumWageBani : Nat) : Rat)
  let art180Credit :=
    if f.optedArt180SameYear && !f.art180AlreadyCreditedInBucketA && bandMult > 0 then
      applyRateRat cassRate (mw6 : Rat)
    else 0
  let netPay := RatUtil.clampNonneg (due - (f.cassWithheldByPayersBani : Rat) - art180Credit - (f.cassDirectPrepaymentsBani : Rat))
  { bandMultiplierMinimumWage := bandMult
    bucketBCassDueExactBani := due
    netCassPayableD212ExactBani := netPay
    exemptFromD212WhenWithheldMatches :=
      !f.optedArt180SameYear && bandMult > 0 && (f.cassWithheldByPayersBani : Rat) == due }

/-- `Art. 174^1` annual CASS on other income
    with the minimum wage in force on 1 January of the income year (`Art. 135^1(3)`), read from the wage
    schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt174s1BucketBCass (f : Art174s1BucketBFacts) : Verdict Art174s1BucketBResult :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani).map
    (evalArt174s1BucketBCassAtJanuaryWage · f)

/-- `Art. 180(1)` optional CASS eligibility category. -/
inductive Art180Category where
  | startsIndependentOrPriorLoss (sportsContract : Bool)
  | earnsBucketBCtoH
  | noIncomeNotExcepted (exceptedArt154 : Bool)
  | incomeWithoutCass
deriving DecidableEq, Repr

/-- `Art. 180(1)`: Eligibility predicate for optional CASS. -/
def isArt180Eligible : Art180Category → Bool
  | .startsIndependentOrPriorLoss sports => !sports
  | .earnsBucketBCtoH => true
  | .noIncomeNotExcepted excepted => !excepted
  | .incomeWithoutCass => true

/-- `Art. 180(2), (5)`: Optional CASS = `10% * 6 * Jan 1 MW`, non-recalculable if subsequently exempt under `Art. 154(1)`,
    with the minimum wage in force on 1 January of the option year (`Art. 135^1(3)`), read from the wage schedule.
    A wage the user gives counts only for a year whose wage is not published. A year before the
    schedule starts is blocked with `beforeCoverage`. -/
def evalArt180OptionalCass (optionYear : Nat) (jan1MinimumWageBani : Option Nat) : Verdict Rat :=
  (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani optionYear jan1MinimumWageBani).map fun wage =>
    applyRateRat cassRate ((6 * wage : Nat) : Rat)

structure Art182s1DependantCassResult where
  perDependantCassExactBani : Rat
  totalCassDueExactBani : Rat
  tranche1AtFiling25ExactBani : Rat
  tranche2ByMay25NextYear75ExactBani : Rat
  tranche2Deadline : Day
deriving DecidableEq, Repr

/-- **Div 12 Resolution (`Art. 182^1(1)-(4)` & `Legea 141/2025 Art. II pct. 38`)**:
    - Starts on 1 August 2025 (`Legea 141/2025 Art. VII alin. (1) lit. g)`): an earlier filing day is
      blocked with `beforeCoverage` and that day.
    - Requires qualifying `Art. 155(1)` payer income for which CASS is due (own optional `Art. 180` CASS
      alone does NOT qualify) and `dependantCount > 0`.
    - Computes `10% * 6 MW` per dependant in `25%` (at filing) + `75%` (by May 25 next year) tranches. -/
def evalArt182s1DependantCassAtJanuaryWage (filingDay : Day) (jan1MinimumWageBani : Nat)
    (payerEarnsQualifyingArt155IncomeWithCass : Bool) (dependantCount : Nat) :
    Verdict Art182s1DependantCassResult :=
  if filingDay < art182s1_effDay then
    .blocked (.beforeCoverage art182s1_effDay)
  else if !payerEarnsQualifyingArt155IncomeWithCass || dependantCount == 0 then
    .blocked (.conflict BlockId.conflictArt182s1IneligibleOrZeroDep 18201)
  else
    let optInYear : Nat := (Core.dayToYmd filingDay).1.toNat
    let perDep : Rat := applyRateRat cassRate ((6 * jan1MinimumWageBani : Nat) : Rat)
    let total : Rat := (dependantCount : Rat) * perDep
    .value {
      perDependantCassExactBani := perDep
      totalCassDueExactBani := total
      tranche1AtFiling25ExactBani := applyRateRat dependantCassTranche1Rate total
      tranche2ByMay25NextYear75ExactBani := applyRateRat dependantCassTranche2Rate total
      tranche2Deadline := d212DeadlineDay optInYear
    }

/-- `Art. 182^1` dependant CASS
    with the minimum wage in force on 1 January of the year of the filing day (`Art. 135^1(3)`), read from
    the wage schedule.
    A wage the user gives counts only for a year whose wage is not published. A filing day before
    1 August 2025 is blocked with `beforeCoverage` and that day before the wage is read
    (`Legea 141/2025 Art. VII alin. (1) lit. g)`). -/
def evalArt182s1DependantCass (filingDay : Day) (jan1MinimumWageBani : Option Nat)
    (payerEarnsQualifyingArt155IncomeWithCass : Bool) (dependantCount : Nat) :
    Verdict Art182s1DependantCassResult :=
  if filingDay < art182s1_effDay then
    .blocked (.beforeCoverage art182s1_effDay)
  else
    (RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani (Core.dayToYmd filingDay).1.toNat jan1MinimumWageBani).bind fun wage =>
      evalArt182s1DependantCassAtJanuaryWage filingDay wage
        payerEarnsQualifyingArt155IncomeWithCass dependantCount

inductive CrossBorderEuActivity where
  | salaryRoAndSalaryEu
  | independentRoAndIndependentEu
  | salaryRoAndIndependentEu
deriving DecidableEq, Repr

structure Art216CrossBorderResult where
  roLegislationApplies : Bool
  owesCasOnForeignIncome : Bool
  owesCassOnForeignIncome : Bool
  owesCamOnForeignIncome : Bool
  usesSalaryBasesArts139_157_220_sup4 : Bool
  usesIndependentBasesArts148_170 : Bool
deriving DecidableEq, Repr

/-- `Arts. 216 & 218`: EU/EEA/CH cross-border social security contributions and base rules. -/
def evalArt216CrossBorderSsc (roLawDeterminedByAuthority : Bool)
    (activity : CrossBorderEuActivity) : Art216CrossBorderResult :=
  if !roLawDeterminedByAuthority then
    { roLegislationApplies := false, owesCasOnForeignIncome := false
      owesCassOnForeignIncome := false, owesCamOnForeignIncome := false
      usesSalaryBasesArts139_157_220_sup4 := false, usesIndependentBasesArts148_170 := false }
  else match activity with
    | .salaryRoAndSalaryEu =>
        { roLegislationApplies := true, owesCasOnForeignIncome := true
          owesCassOnForeignIncome := true, owesCamOnForeignIncome := true
          usesSalaryBasesArts139_157_220_sup4 := true, usesIndependentBasesArts148_170 := false }
    | .independentRoAndIndependentEu | .salaryRoAndIndependentEu =>
        { roLegislationApplies := true, owesCasOnForeignIncome := true
          owesCassOnForeignIncome := true, owesCamOnForeignIncome := false
          usesSalaryBasesArts139_157_220_sup4 := false, usesIndependentBasesArts148_170 := true }

/-- `Art. 220^8(4)`: the CASS exemption of pensioners on pension income "începând cu 1 ianuarie 2028", added by
    `Legea nr. 141/2025 Art. II pct. 40` and repealed from that same day by `OUG nr. 54/2026 Art. 10(1) pct. 6` and
    `Art. 69(3)`, so it exempts no income day. The exemptions of `Art. 154(1)` are other rules. -/
def isArt220s8PensionCassExempt (incomeDay : Day) : Bool :=
  Window.contains { first := ymd 2028 1 1, stop := some (ymd 2028 1 1) } incomeDay

/-- `Art. 220^8(4)` exempts no income day: neither before `2028-01-01`, when it was to start, nor from its repeal on
    that day. -/
theorem art220_8_4_exempts_no_income_day (incomeDay : Day) : isArt220s8PensionCassExempt incomeDay = false := by
  unfold isArt220s8PensionCassExempt Window.contains
  by_cases h : ymd 2028 1 1 ≤ incomeDay
  · simp [Int.not_lt.mpr h]
  · simp [h]

/-- **Div 11 Resolution (`Art. 220^8(2), (3)`)**: Payment deadline for `Art. 180` opt-in:
    - `< 2025-01-01`: `.blocked (.beforeCoverage firstCoveredDay)` (no stored law text before 2025);
    - `[2025-01-01, 2025-07-31]`: `some (ymd 2026 5 25)` verbatim;
    - `> 2025-07-31`: `none` (governed by general current rules). -/
def evalArt220s8Art180OptionDue (optionDay : Day) : Verdict (Option Day) :=
  if optionDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if optionDay ≤ ymd 2025 7 31 then .value (some (ymd 2026 5 25))
  else .value none

/-- `Art. 220^8(1), (5)-(7)`: Whether realization-year historical rules apply (requiring historical text). -/
def isArt220s8HistoricalRealizationRulesApplied (incomeYear : Int) (touristRentalOrIndependentCass : Bool) : Bool :=
  incomeYear == 2024 || (incomeYear == 2025 && touristRentalOrIndependentCass) -- statutory-date: Codul fiscal Art. 220^8(1),(5)-(7) (Legea nr. 239/2025)

/-!
## 9. Deferred `Legea nr. 202/2026` CEI-S & CEI-D Accounts (Strictly Gated `≥ 2027-01-01`, **Div 13**)
-/

inductive CeiAccountKind where
  | ceiS
  | ceiD
deriving DecidableEq, Repr

inductive CeiContributorRole where
  | holderPfaRealSystem
  | holderEmployeePrimaryJob
  | employerPrimaryJob
  | holderIndividualOther
deriving DecidableEq, Repr

structure CeiContributionFacts where
  evalDay : Day
  accountType : CeiAccountKind
  contributor : CeiContributorRole
  contributionBani : Nat
  holderAgeYears : Nat
  hasOpenedPensionRights : Bool
  hasJustifyingDocument : Bool
  hasEmployerContractOrInternalRule : Option Bool  -- Legea 202/2026 Art. 19 pct. 4 (Art. 76(4^1)(k))
  changedPrimaryEmployerMidMonth : Bool            -- Legea 202/2026 Art. 19 pct. 7 (Art. 78(2)(a)(vii))
  priorEmployerMonthDeductionProofBani : Option Nat
  monthlyBaseSalaryBani : Nat
  other33PctBenefitsUsedBani : Nat
deriving DecidableEq, Repr

structure CeiContributionResult where
  contributionPermitted : Bool
  taxDeductibleOrExemptExactBani : Rat
  taxableExcessBenefitExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 13 Resolution (`Legea 202/2026 Arts. 3, 5(2), 7(1)(c), 8(1), 18, 19, 20`)**:
    - Strictly gated `≥ 2027-01-01`, stops at pension opening or age 65 (whichever first).
    - Prohibits employer contributions to CEI-S (`.conflict 202031`).
    - Under `Art. 8(1)`, CEI-D permits ONLY `.holderPfaRealSystem`, `.holderEmployeePrimaryJob`,
      and `.employerPrimaryJob` (`.holderIndividualOther` returns `contributionPermitted := false`!).
    - Employee CEI-D requires justifying doc (`Art. 78(2)(a)(vii)`) AND prior-employer month deduction
      proof when `changedPrimaryEmployerMidMonth = true`.
    - Employer CEI-D requires contract/internal-rule evidence (`Art. 76(4^1)(k)`) and enforces the 33% cap. -/
def evalCeiContribution (f : CeiContributionFacts) : Verdict CeiContributionResult :=
  if f.evalDay < law202_2026_effDay then
    .blocked (.beforeCoverage law202_2026_effDay)
  else if f.hasOpenedPensionRights || 65 ≤ f.holderAgeYears then
    .value { contributionPermitted := false, taxDeductibleOrExemptExactBani := 0, taxableExcessBenefitExactBani := 0 }
  else match f.accountType, f.contributor with
    | .ceiS, .employerPrimaryJob =>
        .blocked (.conflict BlockId.conflictCeiSEmployerContribution 20203)
    | .ceiS, _ =>
        .value { contributionPermitted := true, taxDeductibleOrExemptExactBani := 0, taxableExcessBenefitExactBani := 0 }
    | .ceiD, .holderPfaRealSystem =>
        .value {
          contributionPermitted := true
          taxDeductibleOrExemptExactBani := (f.contributionBani : Rat)
          taxableExcessBenefitExactBani := 0
        }
    | .ceiD, .holderEmployeePrimaryJob =>
        if !f.hasJustifyingDocument then
          .value { contributionPermitted := true, taxDeductibleOrExemptExactBani := 0, taxableExcessBenefitExactBani := 0 }
        else if f.changedPrimaryEmployerMidMonth then
          match f.priorEmployerMonthDeductionProofBani with
          | none => .blocked (.conflict BlockId.conflictCeiMissingPriorEmployerProof 2021907)
          | some priorDed =>
              let ded := RatUtil.clampNonneg ((f.contributionBani : Rat) - (priorDed : Rat))
              .value { contributionPermitted := true, taxDeductibleOrExemptExactBani := ded, taxableExcessBenefitExactBani := 0 }
        else
          .value {
            contributionPermitted := true
            taxDeductibleOrExemptExactBani := (f.contributionBani : Rat)
            taxableExcessBenefitExactBani := 0
          }
    | .ceiD, .employerPrimaryJob =>
        match f.hasEmployerContractOrInternalRule with
        | none => .blocked (.conflict BlockId.conflictCeiMissingEmployerRule 2021904)
        | some false =>
            -- Legea 202/2026 Art. 5(1): employer CEI contribution requires employment contract or internal-rule basis
            .value {
              contributionPermitted := false
              taxDeductibleOrExemptExactBani := 0
              taxableExcessBenefitExactBani := 0
            }
        | some true =>
            let cap33 := applyRateRat ceiDEmployerCeilingRate (f.monthlyBaseSalaryBani : Rat)
            let remCap := RatUtil.clampNonneg (cap33 - (f.other33PctBenefitsUsedBani : Rat))
            let exemptAmt := RatUtil.minRat (f.contributionBani : Rat) remCap
            .value {
              contributionPermitted := true
              taxDeductibleOrExemptExactBani := exemptAmt
              taxableExcessBenefitExactBani := (f.contributionBani : Rat) - exemptAmt
            }
    | .ceiD, .holderIndividualOther =>
        .value { contributionPermitted := false, taxDeductibleOrExemptExactBani := 0, taxableExcessBenefitExactBani := 0 }

structure CeiWithdrawalFacts where
  evalDay : Day
  accountType : CeiAccountKind
  withdrawalAmountBani : Nat
  holderAgeYears : Nat
  hasOpenedPensionRights : Bool
  isHeirWithdrawalAfterDeath : Bool
  adminIsRoResidentOrHasRoPermanentEstablishment : Bool
deriving DecidableEq, Repr

structure CeiWithdrawalResult where
  finalPitWithheldExactBani : Rat
  cassDueExactBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- **Div 13 Resolution (`Legea 202/2026 Arts. 3, 5(3), 11(2)(b), 18, 19 (Arts. 60 pct. 6^1, 96^2, 130(3^2), 155(1)(g)), 20`)**:
    - Before `2027-01-01`: `.blocked (.outOfScope 2022026)`.
    - Early withdrawal by living holder (`< 65`, no pension rights): `.blocked (.conflict 2020503 2020503)`.
    - Permitted for holder with pension/age 65 OR heir lump-sum withdrawal (`Art. 11(2)(b)`):
      CEI-S = 0 PIT & 0 CASS; CEI-D via RO/PE admin = final PIT at the rate of the dated schedule
      (`Art. 96^2`: 10% from 1 January 2027), remitted by 25th next month, & 0 CASS;
      CEI-D via non-RO admin without RO PE = 0 PIT (`Art. 130(3^2)`) & 0 CASS. -/
def evalCeiWithdrawal (f : CeiWithdrawalFacts) : Verdict CeiWithdrawalResult :=
  if f.evalDay < law202_2026_effDay then
    .blocked (.beforeCoverage law202_2026_effDay)
  else
    let permitted := f.isHeirWithdrawalAfterDeath || f.hasOpenedPensionRights || decide (65 ≤ f.holderAgeYears)
    if !permitted then
      .blocked (.conflict BlockId.conflictCeiEarlyWithdrawal 2020503)
    else match f.accountType with
      | .ceiS =>
          .value { finalPitWithheldExactBani := 0, cassDueExactBani := 0, remittanceDayOfNextMonth := 0 }
      | .ceiD =>
          if !f.adminIsRoResidentOrHasRoPermanentEstablishment then
            .value { finalPitWithheldExactBani := 0, cassDueExactBani := 0, remittanceDayOfNextMonth := 0 }
          else
            (RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.eval f.evalDay).bind fun rate =>
            .value {
              finalPitWithheldExactBani := applyRateRat rate (f.withdrawalAmountBani : Rat)
              cassDueExactBani := 0
              remittanceDayOfNextMonth := 25
            }

/-- **Div 13 Resolution (`Art. 93(1)(e)`, `Art. 93(2)(n)`, `Art. 130(3^2)` added by Legea 202/2026)**:
    Income earned during holding is non-taxable via a RO/PE administrator (`false`), and taxed under
    `Art. 130(2)` via a foreign administrator without a RO PE (`true`); strictly gated `≥ 2027-01-01`. -/
def evalCeiHoldingIncomeTaxed (evalDay : Day) (adminIsRoResidentOrHasRoPermanentEstablishment : Bool) : Verdict Bool :=
  if evalDay < law202_2026_effDay then .blocked (.beforeCoverage law202_2026_effDay)
  else .value (!adminIsRoResidentOrHasRoPermanentEstablishment)

/-- `Art. 155(1)(g)` as amended by `Legea 202/2026 Art. 19 pct. 17`: CEI withdrawals NEVER enter the CASS base. -/
def evalCeiWithdrawalInCassBase (evalDay : Day) : Verdict Bool :=
  if evalDay < law202_2026_effDay then .blocked (.beforeCoverage law202_2026_effDay)
  else .value false

/-!
## 10. Universal Soundness Theorems & Divergence-Resolution Verification Suite
-/

private theorem natCast_inv_nonneg (d : Nat) : (0 : Rat) ≤ (d : Rat)⁻¹ := by
  by_cases hd : d = 0
  · subst hd; decide +kernel
  · by_cases h : (0 : Rat) ≤ (d : Rat)⁻¹
    · exact h
    · exfalso
      have hneg : (d : Rat)⁻¹ ≤ 0 := by grind
      have hpos : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hne : (d : Rat) ≠ 0 := by grind
      have hmul : (d : Rat) * (d : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
      have hle0 : (d : Rat) * (d : Rat)⁻¹ ≤ (d : Rat) * 0 :=
        Rat.mul_le_mul_of_nonneg_left hneg (Rat.le_of_lt hpos)
      grind

theorem applyRateRat_nat_nonneg (r : Rate) (n : Nat) : (0 : Rat) ≤ applyRateRat r (n : Rat) := by
  unfold applyRateRat Rate.toRat
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg (natCast_inv_nonneg r.den))

/-- Universal Theorem 1 (`Art. 62`): All 29 verbatim letters of `Art. 62` are distinct. -/
theorem art62_catalogue_29_distinct :
    allArt62Letters.length = 29 ∧ uniqueKeys allArt62Letters = true := by
  decide +kernel

/-- Universal Theorem 2 (`Art. 59(7)`): Non-DTT emigration keeps worldwide tax through `Dec 31` of
    `changeYear + 3` and transitions to RO-source-only on `Jan 1` of `changeYear + 4` (derived strictly from `evalDay`). -/
theorem art59_non_treaty_three_year_tail (changeYear : Nat) :
    evalArt59PitScopeOnCoveredDay { status := .roDomiciledMovedToNonTreatyState changeYear, evalDay := ymd ((changeYear + 3 : Nat) : Int) 12 31 } = .value .worldwide ∧
    evalArt59PitScopeOnCoveredDay { status := .roDomiciledMovedToNonTreatyState changeYear, evalDay := ymd ((changeYear + 4 : Nat) : Int) 1 1 } = .value .roSourceOnly := by
  unfold evalArt59PitScopeOnCoveredDay
  constructor
  · simp
  · have hlt : ymd ((changeYear + 3 : Nat) : Int) 12 31 < ymd ((changeYear + 4 : Nat) : Int) 1 1 := by
      unfold ymd
      simp only [show ¬((12 : Nat) ≤ 2) by omega, show (1 : Nat) ≤ 2 by omega,
        show (12 : Nat) > 2 by omega, show ¬((1 : Nat) > 2) by omega, ↓reduceIte,
        show (((changeYear + 4 : Nat) : Int) - 1) = ((changeYear + 3 : Nat) : Int) by omega]
      change _ < _
      grind
    have hnot : ¬(ymd ((changeYear + 4 : Nat) : Int) 1 1 ≤ ymd ((changeYear + 3 : Nat) : Int) 12 31) :=
      Int.not_le.mpr hlt
    simp only [hnot, ↓reduceIte]

/-- Universal Theorem 3 (`Art. 69^1(2)` / `Art. 73(2)`): Any valid revert year binds the first 2 years
    (`optYear` and `optYear + 1`) strictly to the real system regardless of timely/late filing status. -/
theorem art69_1_option_binds_two_years (o r : Int) (timely : Bool) (h : art69s1RevertYearValid o r = true) :
    evalRealSystemByOption o (some r) (some timely) o = .value true ∧
    evalRealSystemByOption o (some r) (some timely) (o + 1) = .value true := by
  have hr : o + 2 ≤ r := by
    simp only [art69s1RevertYearValid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  cases timely
  · simp only [evalRealSystemByOption, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · simp only [Verdict.value.injEq, decide_eq_true_eq]; omega
    · simp only [Verdict.value.injEq, decide_eq_true_eq]; omega
  · simp only [evalRealSystemByOption, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · simp only [Verdict.value.injEq, Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [Verdict.value.injEq, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem compensateLossesSorted_used_le_cap (year : Int) (vs : List LossVintage) :
    ∀ cap : Rat, 0 ≤ cap → (compensateLossesSorted year cap vs).1 ≤ cap := by
  induction vs with
  | nil => intro cap h; simp [compensateLossesSorted]; exact h
  | cons v rest ih =>
      intro cap h
      simp only [compensateLossesSorted]
      split
      · exact ih cap h
      · split
        · have hu : RatUtil.minRat (RatUtil.clampNonneg v.remainingExactBani) cap ≤ cap := RatUtil.minRat_le_right _ _
          have hr := ih (cap - RatUtil.minRat (RatUtil.clampNonneg v.remainingExactBani) cap) (by grind)
          grind
        · exact ih cap h

/-- Universal Theorem 4 (`Art. 118(4)-(5)` & `Art. 133(27)`): Chronological FIFO loss consumption
    (after oldest-first sorting) NEVER exceeds the yearly cap. -/
theorem art118_fifo_used_le_cap (year : Int) (vs : List LossVintage) :
    ∀ cap : Rat, 0 ≤ cap → (compensateLossesFifo year cap vs).1 ≤ cap := by
  intro cap h
  exact compensateLossesSorted_used_le_cap year (sortLossVintagesOldestFirst vs) cap h

/-- Universal Theorem 5 (`Art. 118(2)(b), (2^4)`): Taxable base after SSC deduction is ALWAYS nonnegative. -/
theorem art118_taxable_after_ssc_nonneg (recalcNet cas cass : Rat) :
    (0 : Rat) ≤ art118TaxableBaseAfterSsc recalcNet cas cass := by
  unfold art118TaxableBaseAfterSsc
  have hle := RatUtil.minRat_le_left (RatUtil.clampNonneg recalcNet) (RatUtil.clampNonneg cas + RatUtil.clampNonneg cass)
  grind

private theorem allocateArt123_1Ceiling_le (btype : RedirectionBeneficiaryKind)
    (inReg : Bool) (maxLegalCap requestedNgoAmt : Rat) (hnn : (0 : Rat) ≤ maxLegalCap)
    (res : Art123s1RedirectionResult)
    (h : allocateArt123s1Ceiling btype inReg maxLegalCap requestedNgoAmt = .value res) :
    res.redirectedAmountExactBani ≤ maxLegalCap ∧
    res.redirectedAmountExactBani = res.scholarshipReimbursedExactBani + res.nonprofitRedirectedExactBani := by
  cases btype with
  | nonprofitOrReligiousUnit =>
      cases inReg
      · simp [allocateArt123s1Ceiling] at h; cases h; exact ⟨hnn, by grind⟩
      · simp [allocateArt123s1Ceiling] at h; cases h
        exact ⟨RatUtil.minRat_le_right _ _, by grind⟩
  | privateScholarship docPaid alsoNgo =>
      cases docPaid with
      | none => simp [allocateArt123s1Ceiling] at h
      | some paid =>
          have hschol : RatUtil.minRat maxLegalCap (paid : Rat) ≤ maxLegalCap := RatUtil.minRat_le_left _ _
          have hngo : RatUtil.minRat requestedNgoAmt (maxLegalCap - RatUtil.minRat maxLegalCap (paid : Rat)) ≤
              maxLegalCap - RatUtil.minRat maxLegalCap (paid : Rat) := RatUtil.minRat_le_right _ _
          cases alsoNgo <;> cases inReg <;>
            (simp [allocateArt123s1Ceiling] at h; cases h; exact ⟨by grind, rfl⟩)

/-- Universal Theorem 6 (`Art. 123^1(1)-(3),(5)-(8)` & `OPANAF 103/2025`): NGO/scholarship redirection
    NEVER exceeds `3.5%` (`35/1000`) of annual salary PIT (for both Form 230 and employer covered-period
    withholding routes, across year-1 and year-2 carryforwards, and for both standalone and combined
    scholarship + nonprofit claims), and ALWAYS decomposes cleanly as
    `scholarshipReimbursedExactBani + nonprofitRedirectedExactBani`. -/
theorem art123_1_redirection_le_3_5_pct (f : Art123s1RedirectionFacts) (res : Art123s1RedirectionResult)
    (h : evalArt123s1RedirectionOnCoveredYear f = .value res) :
    res.redirectedAmountExactBani ≤ applyRateRat evalNgoRedirectionMaxRate (f.annualSalaryPitBani : Rat) ∧
    res.redirectedAmountExactBani = res.scholarshipReimbursedExactBani + res.nonprofitRedirectedExactBani := by
  unfold evalArt123s1RedirectionOnCoveredYear at h
  have hzero : (0 : Rat) ≤ applyRateRat evalNgoRedirectionMaxRate (f.annualSalaryPitBani : Rat) :=
    applyRateRat_nat_nonneg evalNgoRedirectionMaxRate f.annualSalaryPitBani
  dsimp only at h
  split at h
  · cases h
  · rename_i effNgoRate heff
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨hzero, by grind⟩
        · split at h
          · cases h; exact ⟨hzero, by grind⟩
          · split at h
            · split at h
              · cases h; exact ⟨hzero, by grind⟩
              · split at h
                · cases h; exact ⟨hzero, by grind⟩
                · cases hcov : f.coveredPeriodSalaryPitBani with
                  | none => simp only [hcov] at h; cases h
                  | some covPit =>
                      simp only [hcov] at h
                      split at h
                      · cases h
                      · rename_i hleCov
                        have hcovNN : (0 : Rat) ≤ (covPit : Rat) := Rat.natCast_nonneg
                        have hcapNN : (0 : Rat) ≤ ((covPit : Rat) * 35) / 1000 := by
                          grind
                        have halloc := allocateArt123_1Ceiling_le _ _ _ _ hcapNN res h
                        have hcovRat : (covPit : Rat) ≤ (f.annualSalaryPitBani : Rat) :=
                          Rat.natCast_le_natCast.mpr (by omega)
                        have hcapLe : ((covPit : Rat) * 35) / 1000 ≤
                            applyRateRat evalNgoRedirectionMaxRate (f.annualSalaryPitBani : Rat) := by
                          unfold applyRateRat evalNgoRedirectionMaxRate Rate.toRat
                          grind
                        exact ⟨Rat.le_trans halloc.1 hcapLe, halloc.2⟩
            · cases hfirst : f.form230FirstIncomeYear with
              | none => simp only [hfirst] at h; cases h
              | some firstYr =>
                  simp only [hfirst] at h
                  cases hdead : RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (d212DeadlineDay firstYr) with
                  | blocked b => simp only [hdead, Core.Verdict.bind] at h; cases h
                  | ask q y n => simp only [hdead, Core.Verdict.bind] at h; cases h
                  | value effectiveDeadline =>
                      simp only [hdead, Core.Verdict.bind] at h
                      split at h
                      · cases h; exact ⟨hzero, by grind⟩
                      · split at h
                        · cases h; exact ⟨hzero, by grind⟩
                        · have hpitNN : (0 : Rat) ≤ (f.annualSalaryPitBani : Rat) := Rat.natCast_nonneg
                          have hcapEq : ((f.annualSalaryPitBani : Rat) * 35) / 1000 =
                              applyRateRat evalNgoRedirectionMaxRate (f.annualSalaryPitBani : Rat) := by
                            unfold applyRateRat evalNgoRedirectionMaxRate Rate.toRat
                            grind
                          have hcapNN : (0 : Rat) ≤ ((f.annualSalaryPitBani : Rat) * 35) / 1000 := by
                            grind
                          split at h
                          · cases hbt : f.beneficiaryType with
                            | nonprofitOrReligiousUnit =>
                                simp only [hbt] at h
                                have halloc := allocateArt123_1Ceiling_le _ _ _ _ hcapNN res h
                                rw [hcapEq] at halloc
                                exact halloc
                            | privateScholarship docPaid alsoNgo =>
                                cases alsoNgo with
                                | true =>
                                    simp only [hbt] at h
                                    have halloc := allocateArt123_1Ceiling_le _ _ _ _ hcapNN res h
                                    rw [hcapEq] at halloc
                                    exact halloc
                                | false =>
                                    simp only [hbt] at h
                                    cases h
                                    exact ⟨hzero, by grind⟩
                          · have halloc := allocateArt123_1Ceiling_le _ _ _ _ hcapNN res h
                            rw [hcapEq] at halloc
                            exact halloc

/-- Universal Theorem 6b (`Arts. 68^2, 115(1^2)-(2^1), 116(1^1)-(3^2), 123(8)`): ANRP settlement ALWAYS
    separates final withholding from creditable advances, satisfies
    `totalAnnualPitExactBani = finalWithholdingTaxExactBani + annualAssessmentPitDueExactBani`, and settles ONLY
    `annualAssessmentPitDueExactBani - advanceWithheldByCecBankExactBani`. -/
theorem art68_2_anrp_accounting_identities (f : Art68s2AnrpFacts) (res : Art68s2AnrpResult)
    (h : evalArt68s2Anrp f = .value res) :
    res.totalAnnualPitExactBani = res.finalWithholdingTaxExactBani + res.annualAssessmentPitDueExactBani ∧
    res.annualSettlementDiffExactBani = res.annualAssessmentPitDueExactBani - res.advanceWithheldByCecBankExactBani := by
  unfold evalArt68s2Anrp at h
  cases hown : f.isOriginalOwnerOrHeir
  · simp only [hown, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hcrit : 4 ≤ f.art7CriteriaMetCount
    · simp only [hcrit, ↓reduceIte] at h
      cases h; exact ⟨by grind, rfl⟩
    · simp only [hcrit, ↓reduceIte] at h
      by_cases hvalid :
          (!f.operations.all fun op =>
            !op.hasExpenseSubstantiation || op.grossPaymentBani == 0 ||
              decide (0 < op.totalClaimRightValueBani) && decide (op.grossPaymentBani ≤ op.totalClaimRightValueBani)) = true
      · simp only [hvalid] at h
        cases h
      · simp only [hvalid] at h
        cases h; exact ⟨rfl, rfl⟩
  · simp only [hown, ↓reduceIte] at h
    cases h; exact ⟨by grind, by grind⟩

/-- Universal Theorem 7 (`Art. 131(1),(3)-(4)`): Foreign tax credit NEVER exceeds Romanian tax on the item,
    AND `netRoTaxPayableExactBani ≥ 0` across all three relief methods. -/
theorem art131_ftc_bounded_and_nonneg (f : Art131ForeignReliefFacts) (res : Art131ForeignReliefResult)
    (h : evalArt131ForeignRelief f = .value res) :
    res.foreignTaxCreditAllowedExactBani ≤ res.roTaxBeforeReliefExactBani ∧
    (0 : Rat) ≤ res.netRoTaxPayableExactBani := by
  unfold evalArt131ForeignRelief at h
  cases hm : f.method with
  | noTreatyInForce =>
      simp only [hm] at h; cases h
      have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
      exact ⟨hnn, hnn⟩
  | exemptionMethod =>
      simp only [hm] at h
      split at h
      · cases h
        have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
        exact ⟨hnn, hnn⟩
      · cases hb : f.proofMatchesIncomePeriodAndYear with
        | none => simp only [hb] at h; cases h
        | some b =>
            cases b
            · simp only [hb] at h; cases h
              have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
              exact ⟨hnn, hnn⟩
            · simp only [hb] at h; cases h
              exact ⟨applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani, Rat.le_refl⟩
  | creditMethod =>
      simp only [hm] at h
      split at h
      · cases h
        have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
        exact ⟨hnn, hnn⟩
      · cases hb : f.proofMatchesIncomePeriodAndYear with
        | none => simp only [hb] at h; cases h
        | some b =>
            cases b
            · simp only [hb] at h; cases h
              have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
              exact ⟨hnn, hnn⟩
            · simp only [hb] at h
              cases hp : f.foreignTaxPaidRonBani with
              | none => simp only [hp] at h; cases h
              | some paid =>
                  simp only [hp] at h; cases h
                  have hle := RatUtil.minRat_le_right (paid : Rat)
                    (applyRateRat f.roTaxRateOnCategory (f.foreignIncomeTaxableRoBani : Rat))
                  exact ⟨hle, by grind⟩

/-- Universal Theorem 8 (`Art. 170(1)`, `Art. 174(1)`, `Art. 220^8(7)`): every Bucket A CASS base
    before floor is `≤` the cap `ceiling` in minimum wages of 1 January that the core is given, and every
    year before 2025 blocks as before coverage. `art174_bucket_a_public_rule_uses_the_cap_of_the_year`
    shows that the public rule gives it the cap of the year. -/
theorem art174_cap_and_historical_gate (mw ceiling : Nat) (f : Art174BucketAFacts) :
    (f.incomeYear < 2025 →
      evalArt174BucketACassAtJanuaryWage mw ceiling f = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (∀ res, evalArt174BucketACassAtJanuaryWage mw ceiling f = .value res →
      res.baseBeforeFloorExactBani ≤ ((ceiling * mw : Nat) : Rat)) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    unfold evalArt174BucketACassAtJanuaryWage
    simp [firstCoveredIncomeYear, firstCoveredDay, hlt]
  · intro res hv
    unfold evalArt174BucketACassAtJanuaryWage at hv
    by_cases hc : f.incomeYear < firstCoveredIncomeYear
    · simp [hc] at hv
    · simp only [hc, ↓reduceIte] at hv
      by_cases hp : RatUtil.clampNonneg (f.pfaNetIncomeBani : Rat) + (f.sportsGrossBani : Rat) ≤ 0
      · simp only [hp, ↓reduceIte] at hv
        cases hv
        exact Rat.natCast_nonneg
      · simp only [hp, ↓reduceIte] at hv
        cases hv
        exact RatUtil.minRat_le_right _ _

/-- The public rule gives the core the cap of `cassCeilingInMinimumWages` for the income
    year: 60 minimum wages for income of 2025 (`Art. 170(1)` as worded in 2025, "60 de salarii minime
    brute pe țară") and 72 from 2026 (`Legea 239/2025 Art. XII pct. 19`), so the bound of
    `art174_cap_and_historical_gate` is the cap of the year. -/
theorem art174_bucket_a_public_rule_uses_the_cap_of_the_year (f : Art174BucketAFacts) (wage : Nat)
    (hwage : RoFiscal.Calculations.AnnualReturn.januaryMinimumWageBani f.incomeYear f.jan1MinimumWageBani = .value wage)
    (hcovered : 2025 ≤ f.incomeYear) :
    evalArt174BucketACass f =
      evalArt174BucketACassAtJanuaryWage wage (if f.incomeYear < 2026 then 60 else 72) f := by
  unfold evalArt174BucketACass
  rw [hwage]
  simp only [Verdict.bind]
  rw [RoFiscal.Calculations.AnnualReturn.cassCeiling_eval]
  have hfrom : ¬ (ymd (f.incomeYear : Int) 1 1 < ymd 2025 1 1) := by
    rcases Nat.eq_or_lt_of_le hcovered with h | h
    · rw [← h]; decide
    · exact Int.not_lt.mpr (Int.le_of_lt (ymd_jan1_lt (by omega)))
  by_cases hy : f.incomeYear < 2026
  · have hbefore : ymd (f.incomeYear : Int) 1 1 < ymd 2026 1 1 := ymd_jan1_lt (by omega)
    simp [hfrom, hbefore, hy, Verdict.bind]
  · have hafter : ¬ (ymd (f.incomeYear : Int) 1 1 < ymd 2026 1 1) := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hy) with h | h
      · rw [← h]; decide
      · exact Int.not_lt.mpr (Int.le_of_lt (ymd_jan1_lt (by omega)))
    simp [hfrom, hafter, hy, Verdict.bind]

/-- The rules that need the January minimum wage read it from the wage schedule (`Art. 135^1(3)`):
    `4,050 lei` for 2026 (`HG 1506/2024`) and `4,325 lei` for 2027 (`HG 146/2026`), whatever wage the
    user gives, and a year before the schedule starts is blocked with `beforeCoverage`. -/
theorem january_wage_rules_read_the_schedule :
    evalArt180OptionalCass 2026 none = .value 243000 ∧
    evalArt180OptionalCass 2026 (some 432500) = .value 243000 ∧
    evalArt180OptionalCass 2027 (some 405000) = .value 259500 ∧
    evalArt180OptionalCass 2024 (some 405000) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt151SinglePayerWithholdsCas 2026 4860000 none true = .value true ∧
    evalArt151SinglePayerWithholdsCas 2027 4860000 (some 405000) true = .value false ∧
    evalArt174s1SinglePayerWithholdsCass 2027 2430000 none false = .value false ∧
    evalArt174s1SinglePayerWithholdsCass 2027 2595000 none false = .value true ∧
    evalArt174s1SinglePayerWithholdsCass 2024 2595000 none false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (·.bandMultiplierMinimumWage) (evalArt174s1BucketBCass {
      incomeYear := 2027, jan1MinimumWageBani := some 405000, ipNetIncomeBani := 0, otherBucketBNetBani := 2500000
      hasSalaryOrPensionArt154_1_h1 := false, cassWithheldByPayersBani := 0, cassDirectPrepaymentsBani := 0
      optedArt180SameYear := false, art180AlreadyCreditedInBucketA := false }) = .value 0 ∧
    Core.Verdict.map (·.applicableMinFloorBani) (evalArt151Cas {
      incomeYear := 2027, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 6000000
      chosenBaseBani := 5190000, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 }) = .value 5190000 ∧
    evalArt151Cas {
      incomeYear := 2024, casObligated := false, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 0
      chosenBaseBani := 0, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (·.totalCassDueExactBani) (evalArt182s1DependantCass (ymd 2027 3 1) none true 1) =
      .value 259500 ∧
    evalArt182s1DependantCass (ymd 2024 6 1) none true 1 = .blocked (.beforeCoverage (ymd 2025 8 1)) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Universal Theorem 9 (`Art. 182^1(4)`): The 25% filing tranche and 75% May-25 tranche of dependant
    optional CASS ALWAYS sum to the exact total CASS due. -/
theorem art182_1_tranches_sum_to_total (filingDay : Day) (jan1MW depCount : Nat)
    (res : Art182s1DependantCassResult)
    (h : evalArt182s1DependantCassAtJanuaryWage filingDay jan1MW true depCount = .value res) :
    res.tranche1AtFiling25ExactBani + res.tranche2ByMay25NextYear75ExactBani = res.totalCassDueExactBani := by
  unfold evalArt182s1DependantCassAtJanuaryWage at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp only [applyRateRat, dependantCassTranche1Rate, dependantCassTranche2Rate, Rate.toRat]
      grind

/-- Universal Theorem 10 (`Legea 202/2026 Arts. 18 & 20`): the CEI rules start "la data de 1 ianuarie a
    anului următor publicării", 1 January 2027 for the law published in 2026, so every CEI contribution,
    withdrawal, holding check and CASS check before that day is before coverage with that day. -/
theorem cei_strictly_blocked_before_2027
    (fc : CeiContributionFacts) (fw : CeiWithdrawalFacts) (d : Day) (adminRo : Bool)
    (hc : fc.evalDay < ymd 2027 1 1) (hw : fw.evalDay < ymd 2027 1 1) (hd : d < ymd 2027 1 1) :
    evalCeiContribution fc = .blocked (.beforeCoverage (ymd 2027 1 1)) ∧
    evalCeiWithdrawal fw = .blocked (.beforeCoverage (ymd 2027 1 1)) ∧
    evalCeiHoldingIncomeTaxed d adminRo = .blocked (.beforeCoverage (ymd 2027 1 1)) ∧
    evalCeiWithdrawalInCassBase d = .blocked (.beforeCoverage (ymd 2027 1 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalCeiContribution, law202_2026_effDay, hc]
  · simp [evalCeiWithdrawal, law202_2026_effDay, hw]
  · simp [evalCeiHoldingIncomeTaxed, law202_2026_effDay, hd]
  · simp [evalCeiWithdrawalInCassBase, law202_2026_effDay, hd]

/-- Universal Theorem 11 (`Arts. 72(2),(4), 84(3), 68^3(2)`): Exact flat-deduction identities (6% IP, 8% rent, 7% accomm). -/
theorem flat_deduction_identities (gross rent booked : Nat) :
    (evalArt84Rental { channel := .individualTenantArt84, contractualRentBani := rent, landlordExpensesPaidByTenantBani := 0 }).pitDueExactBani =
      (rent : Rat) * ((8 : Rat) / 100) ∧
    evalArt68s3ShortTermAccommodation { incomeYear := 2026, grossReceiptsBani := booked, platformCommissionRetainedBani := 0 } =
      .value {
        statutoryGrossExactBani := (booked : Rat)
        flatDeduction30ExactBani := (booked : Rat) * ((30 : Rat) / 100)
        netAnnualIncomeExactBani := (booked : Rat) * ((70 : Rat) / 100)
        finalAnnualPitExactBani := (booked : Rat) * ((7 : Rat) / 100) } ∧
    evalIpIncomeOnCoveredYear {
      grossBani := gross, category := .standardCreator, ogcFeesBani := 0
      payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false
      optedRealSystemYear := none, requestedRevertYear := none, timelyRevertD212Filed := none
      evalYear := 2026 } =
      .value {
        usesRealSystemArt68 := false, finalWithholdingByPayer := true
        flatDeductionExactBani := (gross : Rat) * ((40 : Rat) / 100)
        netIncomeExactBani := (gross : Rat) * ((60 : Rat) / 100)
        pitDueExactBani := (gross : Rat) * ((6 : Rat) / 100)
        remittanceDayOfNextMonth := 25 } := by
  have hg : (0 : Rat) ≤ (gross : Rat) := Rat.natCast_nonneg
  have hb : (0 : Rat) ≤ (booked : Rat) := Rat.natCast_nonneg
  have h0n : ((0 : Nat) : Rat) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold evalArt84Rental rentalFromGross applyRateRat evalRentalFlatDeductionRate pitStandardRate Rate.toRat
    simp only [h0n, Rat.add_zero]; grind
  · unfold evalArt68s3ShortTermAccommodation firstCoveredIncomeYear RatUtil.clampNonneg applyRateRat shortTermAccommDeductionRate pitStandardRate Rate.toRat
    simp only [Nat.reduceLT, Nat.lt_irrefl, ↓reduceIte, h0n]
    split <;> congr 1 <;> congr 1 <;> grind
  · unfold evalIpIncomeOnCoveredYear Core.Verdict.bind applyRateRat ipFlatDeductionRate pitStandardRate Rate.toRat
    simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
    congr 1; congr 1 <;> grind

/-- Complete kernel-checked regression proving ALL 13 arbitrated divergence resolutions in Gold! -/
theorem all_13_divergences_resolved :
    -- Div 1: Art. 62 has 29 letters; lit. t) requires BOTH reciprocity AND MAE confirmation; lit. b) excludes salaried
    allArt62Letters.length = 29 ∧
    isArt62NonTaxable {
      letter := .litT, recipientEarnsSalary := false, isFerrousOrNonFerrousMetalScrap := false
      isInsuranceAmortizationDrawGain := false, isSpecialCategoryPension := false
      isContributoryPrivateOrBudgetPension := false, isSecuritiesGoldOrRealEstateTransfer := false
      isRealEstateInheritanceOrDonation := false, hasReciprocity := true, hasMaeConfirmation := false } = false ∧
    isArt62NonTaxable {
      letter := .litS1, recipientEarnsSalary := false, isFerrousOrNonFerrousMetalScrap := false
      isInsuranceAmortizationDrawGain := false, isSpecialCategoryPension := false
      isContributoryPrivateOrBudgetPension := false, isSecuritiesGoldOrRealEstateTransfer := false
      isRealEstateInheritanceOrDonation := false, hasReciprocity := false, hasMaeConfirmation := false } = true ∧
    -- Div 2: Art. 63(2) blocks non-notary/lawyer; Art. 63(3) routes to ownCategoryRules
    evalArt63Fiducie (.fiduciaryRemuneration false) = .blocked (.outOfScope BlockId.outOfScopeArt63_2NonNotaryLawyer) ∧
    evalArt63Fiducie (.trustAdministration true) =
      .value { regime := .ownCategoryRules, lossesDefinitiveAndNonDeductible := true, fiduciaryFulfillsConstituentObligations := true } ∧
    -- Div 3: Art. 68(6) base subtracts ALL other deductible expenses (133,000 lei base, 2,660 protocol, 127,340 net!)
    evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 20000000, ordinaryDeductibleBani := 6000000
      privateScholarshipsBani := 300000, protocolExpensesBani := 500000
      staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 300000, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0
      sportSubscriptionBani := 0
      personalEtfAcqBani := 0, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := none
      etfHasArt96_sup1_IntermediaryProof := false
      vehicles := [{ runningCostsBani := 1000000, useKind := .ordinaryCarMixedUse }]
      ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } } =
      .value {
        otherDeductibleExactBani := 6700000, art68_6CalcBaseExactBani := 13300000
        deductibleScholarshipsExactBani := 300000, deductibleProtocolExactBani := 266000
        deductibleSocialExactBani := 0, deductibleEurCappedTotalExactBani := 200000
        deductibleVoluntaryPensionExactBani := 200000, deductibleProfAssocDuesExactBani := 0
        deductibleMandatoryProfOrgExactBani := 0, deductibleVehicleExactBani := 500000
        deductibleRonInterestExactBani := 0, deductibleCeiDExactBani := 0
        totalDeductibleExactBani := 7266000, netIncomeExactBani := 12734000 } ∧
    -- Div 4: Art. 69^1 blocks mid-cycle revert (2025 -> 2028) & Art. 69(3) blocks sub-12-MW published norm
    evalArt69NormEligibilityOnCoveredYear {
      isLiberalProfession := false, inNomenclatorCaen := true, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, priorYearBnrAnnualAvg := none
      optedRealSystemYear := some 2025, requestedRevertYear := some 2028
      timelyRevertD212Filed := some true, evalYear := 2028 } =
      .blocked (.conflict BlockId.conflictArt69s1InvalidRevertYear 6901) ∧
    evalArt69NormTaxAtJanuaryWage 405000 {
      incomeYear := 2026, activities := [{ publishedAnnualNormBani := 3000000, activeDaysInYear := 365, correctionFactorNum := 100, correctionFactorDen := 100 }]
      jan1MinimumWageBani := none, totalDaysInYear := 365 } =
      .blocked (.conflict BlockId.conflictArt69NormBelow12MinimumWage 6903) ∧
    -- Div 5: Art. 85 excludes Art. 68^3 operators; Art. 68^2 gates original owner/heir
    evalArt85ShortTermRooms {
      incomeYear := 2026, roomsCount := some 3, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some true
      grossReceiptsBani := some 2000000, platformCommissionRetainedBani := some 200000 } =
      .blocked (.outOfScope BlockId.outOfScopeArt68s3OperatorInArt85) ∧
    Core.Verdict.map (·.advanceWithheldByCecBankExactBani) (evalArt68s2Anrp {
      operations := [{ grossPaymentBani := 5000000, totalClaimRightValueBani := 5000000, documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := true, art7CriteriaMetCount := 4, annualRealSystemPitDueBani := 0 }) = .value 0 ∧
    -- Div 6: Art. 118 + Art. 133(27) 7-yr pre-2024 FIFO vintage tracking (2018 expires; 2020 & 2023 remain usable!)
    evalArt118LossCarryforward 2026 1000000
      [{ originYear := 2018, remainingExactBani := 500000, isDefinitiveTransitionalLoss := false },
       { originYear := 2020, remainingExactBani := 400000, isDefinitiveTransitionalLoss := false },
       { originYear := 2023, remainingExactBani := 600000, isDefinitiveTransitionalLoss := false }] =
      { annualCap70ExactBani := 700000, lossOffsetUsedExactBani := 700000, recalculatedNetExactBani := 300000
        remainingVintages :=
          [{ originYear := 2020, remainingExactBani := 0, isDefinitiveTransitionalLoss := false },
           { originYear := 2023, remainingExactBani := 300000, isDefinitiveTransitionalLoss := false }]
        expiredDefinitiveLossExactBani := 500000 } ∧
    art118TaxableBaseAfterSsc (-50000) 10000 5000 = 0 ∧
    -- Div 7: Art. 121 blocks pre-2021; Art. 123(1^2) taxes 16% in 2026
    evalArt121Bonus {
      incomeYear := 2020, liabilityBani := 100000, enactedBudgetRateBp := some 500
      paidWithinBudgetDeadline := true, meetsBudgetLawConditions := true } =
      .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt123Settlement {
      incomeYear := 2026, art118TaxableBaseBani := 0, art119NetCapitalGainBani := 100000
      nonWithheldRentAndIpNetBani := 0, advanceWithheldArt68_sup2_Bani := 0 } =
      .value { grossAnnualPitExactBani := 16000, netSettlementExactBani := 16000 } ∧
    -- Div 8: Art. 131(3)(b) denies exemption without payment proof; Art. 130(2^1) uses active months
    evalArt131ForeignRelief {
      countryId := 1, incomeKindId := 1, method := .exemptionMethod
      incomeInArt61Category := true, hasProofForeignTaxPaid := false
      proofMatchesIncomePeriodAndYear := some true
      foreignIncomeTaxableRoBani := 1000000, roTaxRateOnCategory := pitStandardRate
      foreignTaxPaidRonBani := none } =
      .value { roTaxBeforeReliefExactBani := 100000, foreignTaxCreditAllowedExactBani := 0, exemptedRoTaxExactBani := 0, netRoTaxPayableExactBani := 100000, mustDeclareInD212 := true } ∧
    evalArt130ForeignPensionPit 300000 (.standardOrUndocumented 3000000 6 0) = .value 120000 ∧
    -- Div 9: Art. 148(4) voluntary opt-in + invalid floor conflict + Art. 151(3) m=0 fixed to 0
    evalArt151CasAtJanuaryWage 405000 {
      incomeYear := 2026, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 3000000
      chosenBaseBani := 4860000, optsVoluntaryBelow12MinimumWage := true, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 } =
      .value { applicableMinFloorBani := 4860000, effectiveBaseExactBani := 4860000, annualCasDueExactBani := 1215000, additionalD212PayableExactBani := 1215000, priorPaymentsNonRefundable := true } ∧
    evalArt151CasAtJanuaryWage 405000 {
      incomeYear := 2026, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 10000000
      chosenBaseBani := 4860000, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 } =
      .blocked (.conflict BlockId.conflictArt148ChosenBelowFloor 14802) ∧
    evalArt151CasAtJanuaryWage 405000 {
      incomeYear := 2026, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 0
      chosenBaseBani := 100000, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := some 0
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 } =
      .value { applicableMinFloorBani := 0, effectiveBaseExactBani := 0, annualCasDueExactBani := 0, additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := false } ∧
    -- Div 10 & Div 11: Art. 174(9)(b) loss + Art. 180 option = 243,000 bani; income of 2025 is capped
    -- at 60 minimum wages (300,000 lei net -> base 243,000 lei), with or without sports receipts
    evalArt174BucketACassAtJanuaryWage 405000 72 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := -500000
      sportsGrossBani := 0, sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0
      salaryIncomeBani := 0, bucketBCassBaseBani := 0, hasPensionIncome := false
      prevYearArt154Exemption := .none, prevYearOptedArt180 := false, optedArt180SameYear := true } =
      .value { capMultiplierMinimumWage := 72, baseBeforeFloorExactBani := 0, cassRegularArt174_1ExactBani := 0, cassFloorTopUpArt174_6ExactBani := 0, totalAnnualCassExactBani := 243000, sportsExcessCassRefundExactBani := 0, sportsRecapturePit10ExactBani := 0, netCassPayableD212ExactBani := 0 } ∧
    evalArt174BucketACassAtJanuaryWage 405000 60 {
      incomeYear := 2025, jan1MinimumWageBani := none, pfaNetIncomeBani := 30000000
      sportsGrossBani := 0, sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0
      salaryIncomeBani := 0, bucketBCassBaseBani := 0, hasPensionIncome := false
      prevYearArt154Exemption := .none, prevYearOptedArt180 := false, optedArt180SameYear := false } =
      .value { capMultiplierMinimumWage := 60, baseBeforeFloorExactBani := 24300000, cassRegularArt174_1ExactBani := 2430000, cassFloorTopUpArt174_6ExactBani := 0, totalAnnualCassExactBani := 2430000, sportsExcessCassRefundExactBani := 0, sportsRecapturePit10ExactBani := 0, netCassPayableD212ExactBani := 2430000 } ∧
    Core.Verdict.map (·.totalAnnualCassExactBani) (evalArt174BucketACassAtJanuaryWage 405000 60 {
      incomeYear := 2025, jan1MinimumWageBani := none, pfaNetIncomeBani := 30000000
      sportsGrossBani := 100000, sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0
      salaryIncomeBani := 0, bucketBCassBaseBani := 0, hasPensionIncome := false
      prevYearArt154Exemption := .none, prevYearOptedArt180 := false, optedArt180SameYear := false }) =
      .value 2430000 ∧
    evalArt220s8Art180OptionDue (ymd 2024 6 1) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt220s8Art180OptionDue (ymd 2025 7 31) = .value (some (ymd 2026 5 25)) ∧
    -- Div 12: Art. 182^1 blocks when ineligible; succeeds on >= 2025-08-01 with 25%/75% tranches
    evalArt182s1DependantCassAtJanuaryWage (ymd 2026 3 1) 405000 false 1 = .blocked (.conflict BlockId.conflictArt182s1IneligibleOrZeroDep 18201) ∧
    evalArt182s1DependantCassAtJanuaryWage (ymd 2026 3 1) 405000 true 1 =
      .value { perDependantCassExactBani := 243000, totalCassDueExactBani := 243000, tranche1AtFiling25ExactBani := 60750, tranche2ByMay25NextYear75ExactBani := 182250, tranche2Deadline := ymd 2027 5 25 } ∧
    -- Div 13: Legea 202/2026 heir withdrawal permitted on 2027-06-01; early living withdrawal blocked; holding taxed for non-RO admin
    evalCeiWithdrawal {
      evalDay := ymd 2027 6 1, accountType := .ceiD, withdrawalAmountBani := 1000000
      holderAgeYears := 40, hasOpenedPensionRights := false, isHeirWithdrawalAfterDeath := true
      adminIsRoResidentOrHasRoPermanentEstablishment := true } =
      .value { finalPitWithheldExactBani := 100000, cassDueExactBani := 0, remittanceDayOfNextMonth := 25 } ∧
    evalCeiWithdrawal {
      evalDay := ymd 2027 6 1, accountType := .ceiD, withdrawalAmountBani := 1000000
      holderAgeYears := 40, hasOpenedPensionRights := false, isHeirWithdrawalAfterDeath := false
      adminIsRoResidentOrHasRoPermanentEstablishment := true } =
      .blocked (.conflict BlockId.conflictCeiEarlyWithdrawal 2020503) ∧
    evalCeiHoldingIncomeTaxed (ymd 2027 6 1) false = .value true := by
  decide +kernel

/-- Complete kernel-checked audit closure proof for ALL 8 V1 blockers (`B1-B8`), ALL 15 V1 bugs (`D1-D15`),
    and `M1` from `audit_lane_p_astra63.md`, plus positive/negative controls! -/
theorem check_B1_to_B8_and_D1_to_D15_closed :
    -- Calendar helper round-trip controls
    Core.dayToYmd (ymd 2026 12 31) = (2026, 12, 31) ∧
    Core.dayToYmd (ymd 2026 7 1) = (2026, 7, 1) ∧
    Core.dayToYmd (ymd 2025 8 1) = (2025, 8, 1) ∧
    Core.dayToYmd (ymd 2024 2 29) = (2024, 2, 29) ∧
    -- B1: Art. 133(27) 7-year transitional preservation for pre-2024 losses (2020 & 2019 usable in 2026; 2018 expired)
    (evalArt118LossCarryforward 2026 10000 [{ originYear := 2020, remainingExactBani := 5000, isDefinitiveTransitionalLoss := false }]).lossOffsetUsedExactBani = 5000 ∧
    (evalArt118LossCarryforward 2026 10000 [{ originYear := 2019, remainingExactBani := 5000, isDefinitiveTransitionalLoss := false }]).lossOffsetUsedExactBani = 5000 ∧
    (evalArt118LossCarryforward 2026 10000 [{ originYear := 2018, remainingExactBani := 5000, isDefinitiveTransitionalLoss := false }]).lossOffsetUsedExactBani = 0 ∧
    (evalArt118LossCarryforward 2026 10000 [{ originYear := 2018, remainingExactBani := 5000, isDefinitiveTransitionalLoss := false }]).expiredDefinitiveLossExactBani = 5000 ∧
    -- B2: Art. 118(5)(a) strict chronological FIFO regardless of input order ([2025, 2024] == [2024, 2025])
    (let r29 := evalArt118LossCarryforward 2029 10000
       [{ originYear := 2025, remainingExactBani := 7000, isDefinitiveTransitionalLoss := false },
        { originYear := 2024, remainingExactBani := 7000, isDefinitiveTransitionalLoss := false }]
     (evalArt118LossCarryforward 2030 10000 r29.remainingVintages).lossOffsetUsedExactBani) = 7000 ∧
    (let r29 := evalArt118LossCarryforward 2029 10000
       [{ originYear := 2024, remainingExactBani := 7000, isDefinitiveTransitionalLoss := false },
        { originYear := 2025, remainingExactBani := 7000, isDefinitiveTransitionalLoss := false }]
     (evalArt118LossCarryforward 2030 10000 r29.remainingVintages).lossOffsetUsedExactBani) = 7000 ∧
    -- B3: Arts. 68^2, 114(2)(k^1), 115(1^2),(2^1), 116(2)(b) ANRP assignee with 3 criteria -> 10% CEC advance & -200 refund
    evalArt68s2Anrp {
      operations := [{ grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := true }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 0, advanceWithheldByCecBankExactBani := 1000
               annualAssessmentPitDueExactBani := 800, totalAnnualPitExactBani := 800
               annualSettlementDiffExactBani := -200, remittanceDayOfNextMonth := 25 } ∧
    -- B4: Arts. 129(2), 223(2)(g,i), 110(2), 111(1) non-resident category-specific dated rates
    evalArt129OtherNonResident (ymd 2024 12 31) (.gamblingArt110 (some .ordinary)) 1000000 true =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 7 31) (.gamblingArt110 (some .ordinary)) 1000000 true) = .value 30000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 7 31) (.gamblingArt110 (some .ordinary)) 6675000 true) = .value 1165000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .ordinary)) 100000 true) = .value 4000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .ordinary)) 2000000 true) = .value 240000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) .realEstateOver3YrArt111 10000000 true) = .value 100000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) .realEstateUpTo3YrArt111 10000000 true) = .value 300000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) .ordinary10Pct 100000 false) = .value 10000 ∧
    -- B5: Art. 151(4),(13) CAS already paid deducted from additionalD212PayableExactBani (annualCasDueExactBani kept separate)
    evalArt151CasAtJanuaryWage 1000 {
      incomeYear := 2026, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 12000
      chosenBaseBani := 12000, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 3000 } =
      .value { applicableMinFloorBani := 12000, effectiveBaseExactBani := 12000
               annualCasDueExactBani := 3000, additionalD212PayableExactBani := 0, priorPaymentsNonRefundable := false } ∧
    evalArt151CasAtJanuaryWage 1000 {
      incomeYear := 2026, casObligated := true, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 5000
      chosenBaseBani := 12000, optsVoluntaryBelow12MinimumWage := true, midYearExemptionMonths := none
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 1000 } =
      .value { applicableMinFloorBani := 12000, effectiveBaseExactBani := 12000
               annualCasDueExactBani := 3000, additionalD212PayableExactBani := 2000, priorPaymentsNonRefundable := true } ∧
    -- B6: Arts. 122(6)-(7), 174^1(9)-(10) Bucket B Art. 180 same-year filing & isD212FilingRequired
    (evalArt174s1BucketBCassAtJanuaryWage 1000 {
      incomeYear := 2026, jan1MinimumWageBani := none, ipNetIncomeBani := 0, otherBucketBNetBani := 9000
      hasSalaryOrPensionArt154_1_h1 := false, cassWithheldByPayersBani := 600, cassDirectPrepaymentsBani := 0
      optedArt180SameYear := true, art180AlreadyCreditedInBucketA := false }).exemptFromD212WhenWithheldMatches = false ∧
    (evalArt174s1BucketBCassAtJanuaryWage 1000 {
      incomeYear := 2026, jan1MinimumWageBani := none, ipNetIncomeBani := 0, otherBucketBNetBani := 9000
      hasSalaryOrPensionArt154_1_h1 := false, cassWithheldByPayersBani := 600, cassDirectPrepaymentsBani := 0
      optedArt180SameYear := false, art180AlreadyCreditedInBucketA := false }).exemptFromD212WhenWithheldMatches = true ∧
    isD212FilingRequired [] false false false false false = false ∧
    isD212FilingRequired [.finalWithholding] false false true true false = false ∧
    isD212FilingRequired [.finalWithholding] false false true false true = true ∧
    -- B7: Art. 68(5)(g^2,s) & OUG 8/2026 Art. 10(7),(10) strict >= 2026-03-01 gate, Art. 96^1 proof & fee exclusion
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2025, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 10000, peppPaymentDay := some (ymd 2025 6 1)
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2025 6 1), etfSettlementDay := some (ymd 2025 6 1)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 10000, peppPaymentDay := some (ymd 2026 2 28)
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 500, etfPaymentDay := some (ymd 2026 2 28), etfSettlementDay := some (ymd 2026 2 28)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 10000, peppPaymentDay := some (ymd 2026 3 1)
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 500, etfPaymentDay := some (ymd 2026 3 1), etfSettlementDay := some (ymd 2026 3 1)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 19500 ∧
    -- B8: Legea 202/2026 Art. 8(1) CEI-D rejects .holderIndividualOther while CEI-S permits it
    Core.Verdict.map (·.contributionPermitted) (evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiD, contributor := .holderIndividualOther
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 23000 }) = .value false ∧
    Core.Verdict.map (·.contributionPermitted) (evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiS, contributor := .holderIndividualOther
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 23000 }) = .value true ∧
    -- D1: Art. 59(4),(7) evalYear derived from evalDay; departure end-date; >183-day absence check
    evalArt59PitScopeOnCoveredDay { status := .roDomiciledMovedToNonTreatyState 2023, evalDay := ymd 2026 12 31 } = .value .worldwide ∧
    evalArt59PitScopeOnCoveredDay { status := .roDomiciledMovedToNonTreatyState 2023, evalDay := ymd 2027 1 1 } = .value .roSourceOnly ∧
    evalArt59PitScopeOnCoveredDay { status := .foreignResidentOver183Days (ymd 2026 1 1) (some (ymd 2026 9 1)), evalDay := ymd 2026 9 2 } = .value .roSourceOnly ∧
    evalArt59DepartureFormDue (ymd 2026 10 1) 183 = none ∧
    evalArt59DepartureFormDue (ymd 2026 10 1) 184 = some (ymd 2026 9 1) ∧
    -- D2: Art. 68(5)(j),(7)(k) 50% mixed-use deduction capped to ONE car (two 20,000 cars -> 10,000)
    Core.Verdict.map (·.deductibleVehicleExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 0, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := none, etfHasArt96_sup1_IntermediaryProof := false
      vehicles := [{ runningCostsBani := 20000, useKind := .ordinaryCarMixedUse },
                   { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }]
      ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0, hasFxNonBankInterest := false
      ceiDContributionsBani := 0, ceiDEligibility := none, bnrRateEur := none }) = .value 10000 ∧
    -- D3: Art. 69(5) preserves the full-year norm. HG 1/2016 IV point 8(10) prorates the second activity.
    Core.Verdict.map (·.annualPitExactBani) (evalArt69NormTaxAtJanuaryWage 1000 {
      incomeYear := 2028, activities := [{ publishedAnnualNormBani := 12000, activeDaysInYear := 366, correctionFactorNum := 1, correctionFactorDen := 1 },
                     { publishedAnnualNormBani := 24000, activeDaysInYear := 183, correctionFactorNum := 1, correctionFactorDen := 1 }]
      jan1MinimumWageBani := none, totalDaysInYear := 366 }) = .value (1200 + 2400 * 183 / 365) ∧
    evalArt69NormTaxAtJanuaryWage 1000 { incomeYear := 2026, activities := [], jan1MinimumWageBani := none, totalDaysInYear := 365 } =
      .blocked (.conflict BlockId.conflictArt69EmptyActivities 6906) ∧
    -- D4: Art. 123^1(6)-(8) employer written agreement, covered-year gate & actual covered PIT (July 1 uniform 60k -> 2,100; May 2027 -> 0 for 2026)
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 60000, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true }) = .value 2100 ∧
    Core.Verdict.map (·.permitted) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 60000, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true }) = .value false ∧
    Core.Verdict.map (·.permitted) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 60000, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := false }) = .value false ∧
    -- D5: Arts. 130(2)-(2^2), 100(2) foreign private lump sum net-contribution basis (20,000) & reject gross>0 with 0 months
    evalArt130ForeignPensionPit 300000 (.comparablePrivateLumpSum [{ grossBani := 3000000, documentedNetContributionsBani := 2500000, deductibleCassBani := 0 }]) = .value 20000 ∧
    evalArt130ForeignPensionPit 300000 (.standardOrUndocumented 100000 0 0) =
      .blocked (.conflict BlockId.conflictArt130InvalidMonths 130021) ∧
    -- D6: Art. 131(1),(4) proof bound to same income, period & payment year
    evalArt131ForeignRelief {
      countryId := 1, incomeKindId := 2, method := .creditMethod, incomeInArt61Category := true
      hasProofForeignTaxPaid := true, proofMatchesIncomePeriodAndYear := none
      foreignIncomeTaxableRoBani := 10000, roTaxRateOnCategory := pitStandardRate, foreignTaxPaidRonBani := some 800 } =
      .blocked (.missing [.inputFact "f_proof_matches_income_period_and_year" []]) ∧
    Core.Verdict.map (·.netRoTaxPayableExactBani) (evalArt131ForeignRelief {
      countryId := 1, incomeKindId := 2, method := .creditMethod, incomeInArt61Category := true
      hasProofForeignTaxPaid := true, proofMatchesIncomePeriodAndYear := some false
      foreignIncomeTaxableRoBani := 10000, roTaxRateOnCategory := pitStandardRate, foreignTaxPaidRonBani := some 800 }) = .value 1000 ∧
    -- D6b: Art. 131 portfolio row-indexed missing-fact blockers ignore rows where relief cannot apply
    (let row0 : Art131ForeignReliefFacts := {
        countryId := 1, incomeKindId := 1, method := .noTreatyInForce, incomeInArt61Category := true
        hasProofForeignTaxPaid := true, proofMatchesIncomePeriodAndYear := none
        foreignIncomeTaxableRoBani := 10000, roTaxRateOnCategory := pitStandardRate, foreignTaxPaidRonBani := none }
      let row1Proof : Art131ForeignReliefFacts := {
        countryId := 2, incomeKindId := 1, method := .creditMethod, incomeInArt61Category := true
        hasProofForeignTaxPaid := true, proofMatchesIncomePeriodAndYear := none
        foreignIncomeTaxableRoBani := 10000, roTaxRateOnCategory := pitStandardRate, foreignTaxPaidRonBani := none }
      let row1Paid : Art131ForeignReliefFacts := { row1Proof with proofMatchesIncomePeriodAndYear := some true }
      let row2Paid : Art131ForeignReliefFacts := { row1Paid with countryId := 3 }
      let row2Proof : Art131ForeignReliefFacts := { row1Proof with countryId := 3, method := .exemptionMethod }
      evalArt131ForeignReliefPortfolio [row0, row1Proof] =
        .blocked (.missing [.inputFact "items_proof_matches_income_period_and_year" [1]]) ∧
      evalArt131ForeignReliefPortfolio [row0, row1Paid] =
        .blocked (.missing [.inputFact "items_foreign_tax_paid_ron_lei" [1]]) ∧
      evalArt131ForeignReliefPortfolio [row0, row1Proof, row2Paid] =
        .blocked (.missing [.inputFact "items_proof_matches_income_period_and_year" [1]]) ∧
      evalArt131ForeignReliefPortfolio [row0, row1Paid, row2Proof] =
        .blocked (.missing [.inputFact "items_proof_matches_income_period_and_year" [2]]) ∧
      evalArt131ForeignReliefPortfolio [row0, row1Paid, row2Paid] =
        .blocked (.missing [.inputFact "items_foreign_tax_paid_ron_lei" [1], .inputFact "items_foreign_tax_paid_ron_lei" [2]])) ∧
    -- D7: Arts. 136-137, 151(3) foreign coverage overrides domicile; prosumer consulting stays obligated; casObligated=false -> 0
    isArt136CasContributor true true false false 365 = false ∧
    isCasObligated {
      coveredByForeignEuOrBilateralSsc := false, domicileOrResidenceInRo := true
      euOrBilateralCoordinationRo := false, isDigitalNomad := false, daysInRo12m := 365
      hasProsumerUnder27kWNonOug44Income := true, hasNonProsumerIndependentIncome := true
      hasOrdinaryIpIncome := false, hasArt72_3IpSpecialIncome := false
      isOwnPensionSystemOrPensioner := false, isSalariedIndividual := false, isArt60PitExempt := false } = true ∧
    Core.Verdict.map (·.annualCasDueExactBani) (evalArt151CasAtJanuaryWage 1000 {
      incomeYear := 2026, casObligated := false, jan1MinimumWageBani := none, cumulatedRealizedIncomeBani := 12000
      chosenBaseBani := 12000, optsVoluntaryBelow12MinimumWage := false, midYearExemptionMonths := some 3
      casWithheldByPayersBani := 0, casPaidAlreadyBani := 0 }) = .value 0 ∧
    -- D8: Arts. 154(1)(h^1), 174(8) salaried IP-only -> 0 Bucket B CASS; other Art. 154 exemptions do NOT waive Bucket A top-up
    (evalArt174s1BucketBCassAtJanuaryWage 1000 {
      incomeYear := 2026, jan1MinimumWageBani := none, ipNetIncomeBani := 12000, otherBucketBNetBani := 0
      hasSalaryOrPensionArt154_1_h1 := true, cassWithheldByPayersBani := 0, cassDirectPrepaymentsBani := 0
      optedArt180SameYear := false, art180AlreadyCreditedInBucketA := false }).bucketBCassDueExactBani = 0 ∧
    art174TopUpWaived 1000 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := 2000, sportsGrossBani := 0
      sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0, salaryIncomeBani := 0, bucketBCassBaseBani := 0
      hasPensionIncome := false, prevYearArt154Exemption := .otherArt154Exemption, prevYearOptedArt180 := false, optedArt180SameYear := false } = false ∧
    art174TopUpWaived 1000 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := 2000, sportsGrossBani := 0
      sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0, salaryIncomeBani := 0, bucketBCassBaseBani := 0
      hasPensionIncome := false, prevYearArt154Exemption := .art154_1_e_DisabledPerson, prevYearOptedArt180 := false, optedArt180SameYear := false } = true ∧
    -- D9: Art. 182^1(1) gated strictly on >= 2025-08-01 & qualifying Art. 155 income
    evalArt182s1DependantCassAtJanuaryWage (ymd 2024 6 1) 1000 true 1 = .blocked (.beforeCoverage (ymd 2025 8 1)) ∧
    evalArt182s1DependantCassAtJanuaryWage (ymd 2025 7 31) 1000 true 1 = .blocked (.beforeCoverage (ymd 2025 8 1)) ∧
    Core.Verdict.map (·.totalCassDueExactBani) (evalArt182s1DependantCassAtJanuaryWage (ymd 2025 8 1) 1000 true 1) = .value 600 ∧
    -- D10: Arts. 123(1^2), 133(34)-(35), 220^8(5)-(6) pre-2026 gates & definitive 2025 tourist loss
    evalArt123Settlement {
      incomeYear := 2025, art118TaxableBaseBani := 0, art119NetCapitalGainBani := 100000
      nonWithheldRentAndIpNetBani := 0, advanceWithheldArt68_sup2_Bani := 0 } =
      (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd 2025 1 1)).map (fun rate =>
        { grossAnnualPitExactBani := applyRateRat rate 100000
          netSettlementExactBani := applyRateRat rate 100000 }) ∧
    evalArt68s3ShortTermAccommodation { incomeYear := 2025, grossReceiptsBani := 10000, platformCommissionRetainedBani := 0 } =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    (evalArt118LossCarryforward 2026 10000 [{ originYear := 2025, remainingExactBani := 5000, isDefinitiveTransitionalLoss := true }]).lossOffsetUsedExactBani = 0 ∧
    -- D11: Arts. 126(1), 118(2),(4) non-resident PE PFA deducts usable prior loss (10,000 - 5,000 -> 500 PIT before SSC)
    evalArt126NonResidentPermanentEstablishmentPfa 10000 0 5000 0 0 =
      { annualNetBeforeLossExactBani := 10000, recalculatedNetAfterLossExactBani := 5000, taxableBaseAfterSscExactBani := 5000, pit10ExactBani := 500 } ∧
    -- D12: Legea 202/2026 Arts. 5, 19 pts. 4, 7 employer contract/rule, mid-month prior employer proof, & Art. 68 age 65 gate
    evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiD, contributor := .employerPrimaryJob
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 23000 } =
      .blocked (.conflict BlockId.conflictCeiMissingEmployerRule 2021904) ∧
    evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiD, contributor := .holderEmployeePrimaryJob
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := true, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 0 } =
      .blocked (.conflict BlockId.conflictCeiMissingPriorEmployerProof 2021907) ∧
    Core.Verdict.map (·.deductibleCeiDExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2027, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 0, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := none, etfHasArt96_sup1_IntermediaryProof := false
      vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0, hasFxNonBankInterest := false
      ceiDContributionsBani := 20000, ceiDEligibility := some { holderAgeYears := 65, hasOpenedPensionRights := false }
      bnrRateEur := none }) = .value 0 ∧
    -- D13: Arts. 68^1(3), 153(2), 174(5) foreign coverage excludes CASS -> PIT = 1,000 on 10,000 gross
    Core.Verdict.map (·.finalPitWithheldExactBani) (evalArt68s1SportsAtJanuaryWage 1000 72 {
      incomeYear := 2026, grossPaymentBani := 10000, ytdSportsCassBaseBeforeBani := 0, jan1MinimumWageBani := none
      payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false
      cassApplicable := false }) = .value 1000 ∧
    Core.Verdict.map (·.finalPitWithheldExactBani) (evalArt68s1SportsAtJanuaryWage 1000 72 {
      incomeYear := 2026, grossPaymentBani := 10000, ytdSportsCassBaseBeforeBani := 0, jan1MinimumWageBani := none
      payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false
      cassApplicable := true }) = .value 900 ∧
    -- D14: Arts. 69^1(2)-(3), 73(2)-(3) timely D212 required for 2025 -> 2027 reversion
    evalRealSystemByOption 2025 (some 2027) none 2027 = .blocked (.conflict BlockId.conflictArt69s1MissingTimelyD212 69012) ∧
    evalRealSystemByOption 2025 (some 2027) (some false) 2027 = .value true ∧
    evalRealSystemByOption 2025 (some 2027) (some true) 2027 = .value false ∧
    -- D15: Arts. 83(3), 85 max 30 uninterrupted days to same guest (30 passes, 31 blocked)
    Core.Verdict.map (·.finalAnnualPitExactBani) (evalArt85ShortTermRooms {
      incomeYear := 2026, roomsCount := some 1, maxContinuousDaysSingleGuest := some 30
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 10000, platformCommissionRetainedBani := some 0 }) = .value 700 ∧
    evalArt85ShortTermRooms {
      incomeYear := 2026, roomsCount := some 1, maxContinuousDaysSingleGuest := some 31
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 10000, platformCommissionRetainedBani := some 0 } =
      .blocked (.outOfScope BlockId.outOfScopeArt85Over30Days) ∧
    -- M1: Art. 124 rejects coOwnerCount == 0 even with explicit fractional share
    evalArt124CoOwnerShare 30000 (some (1, 2)) 0 = .blocked (.conflict BlockId.conflictArt124InvalidShareOrOwners 12400) ∧
    evalArt124CoOwnerShare 30000 (some (1, 2)) 2 = .value 15000 := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Complete kernel-checked V2 audit closure proof for ALL 4 V2 blockers (`B1-B4`) and ALL 9 V2 bugs (`D1-D9`)
    from `recheck_lane_p_astra63_v2.md`, plus positive and negative controls! -/
theorem case2_B1_to_B4_and_D1_to_D9_closed :
    -- V2 B1: ANRP multi-operation, proportional instalment cost (Art. 116(3^2)), final vs advance separated (Art. 115(2)-(2^1))
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := true },
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := true }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 0, advanceWithheldByCecBankExactBani := 2000
               annualAssessmentPitDueExactBani := 1600, totalAnnualPitExactBani := 1600
               annualSettlementDiffExactBani := -400, remittanceDayOfNextMonth := 25 } ∧
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 20000, documentedTotalCostBani := 4000, hasExpenseSubstantiation := true }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 0, advanceWithheldByCecBankExactBani := 1000
               annualAssessmentPitDueExactBani := 800, totalAnnualPitExactBani := 800
               annualSettlementDiffExactBani := -200, remittanceDayOfNextMonth := 25 } ∧
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := true
               finalWithholdingTaxExactBani := 1000, advanceWithheldByCecBankExactBani := 0
               annualAssessmentPitDueExactBani := 0, totalAnnualPitExactBani := 1000
               annualSettlementDiffExactBani := 0, remittanceDayOfNextMonth := 25 } ∧
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 0, hasExpenseSubstantiation := false },
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 4, annualRealSystemPitDueBani := 1600 } =
      .value { route := .independentActivityArt68s2, qualifiedAsIndependentActivity := true
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 0, advanceWithheldByCecBankExactBani := 2000
               annualAssessmentPitDueExactBani := 1600, totalAnnualPitExactBani := 1600
               annualSettlementDiffExactBani := -400, remittanceDayOfNextMonth := 25 } ∧
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 5000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := true }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 116032) ∧
    -- V2 B2: Non-resident gambling special games (Art. 110(2^2),(4)(b)): 6,675,000 -> 0; 6,675,100 -> 40; unknown -> blocked
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675000 true) = .value 0 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675100 true) = .value 40 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .ordinary)) 6675000 true) = .value 1175000 ∧
    Core.Verdict.map (·.finalPitExactBani) (evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .ordinary)) 6675100 true) = .value 1175040 ∧
    evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 none) 100000 true =
      .blocked (.conflict BlockId.conflictArt110UnknownGamblingKind 11004) ∧
    -- V2 B3: Reportable PFA fiscal loss triggers D212 (even alone or alongside exempt salary); true inactivity stays false
    isD212FilingRequired [] false true false false false = true ∧
    isD212FilingRequired [.salaries] false true false false false = true ∧
    isD212FilingRequired [] false false false false false = false ∧
    isD212FilingRequired [.salaries] false false false false false = false ∧
    -- V2 B4: Complete March 2026 & payment-year cash-basis gates (Art. 68(4)(b), 68(5)(g^1,g^2,s), OUG 8/2026 Art. 10(6),(7),(10))
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2025, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 10000, occupationalPensionPaymentDay := some (ymd 2025 6 1)
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 0, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := none, etfHasArt96_sup1_IntermediaryProof := false
      vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0, hasFxNonBankInterest := false
      ceiDContributionsBani := 0, ceiDEligibility := none, bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 10000, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 0, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := none, etfHasArt96_sup1_IntermediaryProof := false
      vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0, hasFxNonBankInterest := false
      ceiDContributionsBani := 0, ceiDEligibility := none, bnrRateEur := some { ron4 := 50000, pos := by omega } } =
      .blocked (.missing [.inputFact "f_occupational_pension_payment_date" []]) ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 10000, occupationalPensionPaymentDay := some (ymd 2026 2 28)
      peppContributionBani := 10000, peppPaymentDay := some (ymd 2027 1 1)
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 2 27), etfSettlementDay := some (ymd 2026 3 2)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 10000, occupationalPensionPaymentDay := some (ymd 2026 3 1)
      peppContributionBani := 10000, peppPaymentDay := some (ymd 2026 3 1)
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 3 1), etfSettlementDay := some (ymd 2026 3 2)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 30000 ∧
    evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := none, etfSettlementDay := some (ymd 2026 3 2)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } } =
      .blocked (.missing [.inputFact "f_etf_payment_date" []]) ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 12 31), etfSettlementDay := some (ymd 2027 1 2)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 10000 ∧
    -- V2 D1: Art. 68(5)(j) 1-ordinary-car-per-person cap (2 exclusive -> 20k; 1 exclusive + 1 mixed -> 20k; special exempt outside cap)
    evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .ordinaryCarExclusiveBusiness },
      { runningCostsBani := 20000, useKind := .ordinaryCarExclusiveBusiness }] = 20000 ∧
    evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .ordinaryCarExclusiveBusiness },
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }] = 20000 ∧
    evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse },
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }] = 10000 ∧
    evalArt68VehicleDeduction [
      { runningCostsBani := 20000, useKind := .specialPurposeOrNonCarExempt },
      { runningCostsBani := 20000, useKind := .ordinaryCarExclusiveBusiness },
      { runningCostsBani := 20000, useKind := .ordinaryCarMixedUse }] = 40000 ∧
    -- V2 D2: Art. 123^1(6)-(8) actual covered salary PIT (all Jul-Dec -> 4,200; all Jan-Jun -> 0; uniform -> 2,100; missing/over -> blocked)
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 120000, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 0, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true }) = .value 0 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true } = .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12307) ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 120001, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none, viaEmployerWithholdingOption := true
      hasWrittenEmployerAgreement := true } = .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12307) ∧
    -- V2 D3: Art. 123^1(1)-(2),(9)-(10) private scholarship does NOT require ANAF registry listing; nonprofit still does
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 4200) false
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026, viaEmployerWithholdingOption := false
      hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 4200, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026, viaEmployerWithholdingOption := false
      hasWrittenEmployerAgreement := false } =
      .value { permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 0, mustRefuseUnregistered := true, forfeitedLateFiling := false } ∧
    -- V2 D4: Arts. 100(2),(4), 130(2) per-fund lump-sum allowance (1.1M/1M -> 0 + 1.9M/1M -> 60k = 60k, NOT 40k; empty blocked)
    evalArt130ForeignPensionPit 300000 (.comparablePrivateLumpSum [
      { grossBani := 1100000, documentedNetContributionsBani := 1000000, deductibleCassBani := 0 },
      { grossBani := 1900000, documentedNetContributionsBani := 1000000, deductibleCassBani := 0 }]) = .value 60000 ∧
    evalArt130ForeignPensionPit 300000 (.comparablePrivateLumpSum []) =
      .blocked (.conflict BlockId.conflictArt130InvalidMonths 130021) ∧
    -- V2 D5: Arts. 137(1)(b),(b^1), 150, 151(6) prosumer + ordinary IP -> CAS obligated; salaried IP single-payer -> false
    isCasObligated {
      coveredByForeignEuOrBilateralSsc := false, domicileOrResidenceInRo := true
      euOrBilateralCoordinationRo := false, isDigitalNomad := false, daysInRo12m := 365
      hasProsumerUnder27kWNonOug44Income := true, hasNonProsumerIndependentIncome := false
      hasOrdinaryIpIncome := true, hasArt72_3IpSpecialIncome := false
      isOwnPensionSystemOrPensioner := false, isSalariedIndividual := false, isArt60PitExempt := false } = true ∧
    isCasObligated {
      coveredByForeignEuOrBilateralSsc := false, domicileOrResidenceInRo := true
      euOrBilateralCoordinationRo := false, isDigitalNomad := false, daysInRo12m := 365
      hasProsumerUnder27kWNonOug44Income := true, hasNonProsumerIndependentIncome := false
      hasOrdinaryIpIncome := true, hasArt72_3IpSpecialIncome := false
      isOwnPensionSystemOrPensioner := false, isSalariedIndividual := true, isArt60PitExempt := false } = false ∧
    art151SinglePayerWithholdsCasAtJanuaryWage 12000 1000 false = false ∧
    art151SinglePayerWithholdsCasAtJanuaryWage 12000 1000 true = true ∧
    -- V2 D6: Art. 154(1)(b) is young people <= 26 from child-protection system (waives floor -> 200); persecuted/veteran does NOT waive (-> 600)
    Core.Verdict.map (·.totalAnnualCassExactBani) (evalArt174BucketACassAtJanuaryWage 1000 72 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := 2000, sportsGrossBani := 0
      sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0, salaryIncomeBani := 0, bucketBCassBaseBani := 0
      hasPensionIncome := false, prevYearArt154Exemption := .art154_1_b_YoungFromChildProtectionSystem
      prevYearOptedArt180 := false, optedArt180SameYear := false }) = .value 200 ∧
    Core.Verdict.map (·.totalAnnualCassExactBani) (evalArt174BucketACassAtJanuaryWage 1000 72 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := 2000, sportsGrossBani := 0
      sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 0, salaryIncomeBani := 0, bucketBCassBaseBani := 0
      hasPensionIncome := false, prevYearArt154Exemption := .persecutedOrVeteranNotInArt174_8
      prevYearOptedArt180 := false, optedArt180SameYear := false }) = .value 600 ∧
    -- V2 D7: Legea 202/2026 Art. 5(1) employer CEI contribution without contract/internal rule is NOT permitted (false, 0, 0)
    evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiD, contributor := .employerPrimaryJob
      contributionBani := 20000, holderAgeYears := 38, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := some false
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 100000, other33PctBenefitsUsedBani := 23000 } =
      .value { contributionPermitted := false, taxDeductibleOrExemptExactBani := 0, taxableExcessBenefitExactBani := 0 } ∧
    -- V2 D8: Arts. 126(1)-(2), 118(2),(2^2)-(2^4), 123(1) non-resident PE deducts eligible SSC after loss (10k - 5k loss - 1k CASS -> 400 PIT)
    evalArt126NonResidentPermanentEstablishmentPfa 10000 0 5000 0 1000 =
      { annualNetBeforeLossExactBani := 10000, recalculatedNetAfterLossExactBani := 5000, taxableBaseAfterSscExactBani := 4000, pit10ExactBani := 400 } ∧
    -- V2 D9: Arts. 174(16), 174^1(12) direct CASS prepayments reduce netCassPayableD212ExactBani to 0 while keeping declared due intact
    Core.Verdict.map (fun r => (r.totalAnnualCassExactBani, r.netCassPayableD212ExactBani)) (evalArt174BucketACassAtJanuaryWage 1000 72 {
      incomeYear := 2026, jan1MinimumWageBani := none, pfaNetIncomeBani := 10000, sportsGrossBani := 0
      sportsCassWithheldBani := 0, cassDirectPrepaymentsBani := 1000, salaryIncomeBani := 0, bucketBCassBaseBani := 0
      hasPensionIncome := false, prevYearArt154Exemption := .none, prevYearOptedArt180 := false, optedArt180SameYear := false }) =
      .value (1000, 0) ∧
    (let r := evalArt174s1BucketBCassAtJanuaryWage 1000 {
        incomeYear := 2026, jan1MinimumWageBani := none, ipNetIncomeBani := 0, otherBucketBNetBani := 12000
        hasSalaryOrPensionArt154_1_h1 := false, cassWithheldByPayersBani := 0, cassDirectPrepaymentsBani := 1200
        optedArt180SameYear := false, art180AlreadyCreditedInBucketA := false }
     (r.bucketBCassDueExactBani, r.netCassPayableD212ExactBani, r.exemptFromD212WhenWithheldMatches)) = (1200, 0, false) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Complete kernel-checked V3 audit closure proof for ALL 5 remaining items (`B1` blocker + `D1-D4` bugs)
    from `recheck_lane_p_astra63_v3.md`, including all 3 ANRP table rows, exempt gambling self-declaration,
    year-end ETF payment/settlement allocation, Form 230 non-employer duration expiry, and private scholarship
    documented expenditure cap & priority. -/
theorem case3_B1_and_D1_to_D4_closed :
    -- V3 B1 Row 1: Single undocumented 10k ANRP op (< 4 criteria) -> final=1000, advance=0, assess=0, total=1000, diff=0, finalOnly=true
    evalArt68s2Anrp {
      operations := [{ grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := true
               finalWithholdingTaxExactBani := 1000, advanceWithheldByCecBankExactBani := 0
               annualAssessmentPitDueExactBani := 0, totalAnnualPitExactBani := 1000
               annualSettlementDiffExactBani := 0, remittanceDayOfNextMonth := 25 } ∧
    -- V3 B1 Row 2: Mixed batch (10k w/ 2k doc cost + 10k undoc) -> final=1000, advance=1000, assess=800, total=1800, diff=-200, finalOnly=false
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 2000, hasExpenseSubstantiation := true },
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 1000, advanceWithheldByCecBankExactBani := 1000
               annualAssessmentPitDueExactBani := 800, totalAnnualPitExactBani := 1800
               annualSettlementDiffExactBani := -200, remittanceDayOfNextMonth := 25 } ∧
    -- V3 B1 Row 3: Two documented ops (10k w/ 1k doc cost each) -> final=0, advance=2000, assess=1800, total=1800, diff=-200, finalOnly=false
    evalArt68s2Anrp {
      operations := [
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 1000, hasExpenseSubstantiation := true },
        { grossPaymentBani := 10000, totalClaimRightValueBani := 10000, documentedTotalCostBani := 1000, hasExpenseSubstantiation := true }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 3, annualRealSystemPitDueBani := 0 } =
      .value { route := .otherSourcesArt114_2_k1, qualifiedAsIndependentActivity := false
               isFinalWithholdingOnly := false
               finalWithholdingTaxExactBani := 0, advanceWithheldByCecBankExactBani := 2000
               annualAssessmentPitDueExactBani := 1800, totalAnnualPitExactBani := 1800
               annualSettlementDiffExactBani := -200, remittanceDayOfNextMonth := 25 } ∧
    -- V3 D1: Exempt casino/poker/slot/scratch payout <= 6,675,000 returns mustSelfDeclareAndPay=false even when not withheld; above threshold respects !withheld
    evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675000 false =
      .value { finalPitExactBani := 0, mustSelfDeclareAndPay := false } ∧
    evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6674999 false =
      .value { finalPitExactBani := 0, mustSelfDeclareAndPay := false } ∧
    evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675100 false =
      .value { finalPitExactBani := 40, mustSelfDeclareAndPay := true } ∧
    evalArt129OtherNonResident (ymd 2025 8 1) (.gamblingArt110 (some .casinoPokerSlotScratch)) 6675100 true =
      .value { finalPitExactBani := 40, mustSelfDeclareAndPay := false } ∧
    -- V3 D2: Year-end ETF paid 2026-12-30 settled 2027-01-04 -> 10,000 in 2026, 0 in 2027; Feb 27/Mar 2 -> 0; Jan 1/Jan 3 -> 0 in 2026 & 10,000 in 2027; settlement < payment -> conflict 6805
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 12 30), etfSettlementDay := some (ymd 2027 1 4)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 10000 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2027, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 12 30), etfSettlementDay := some (ymd 2027 1 4)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 2 27), etfSettlementDay := some (ymd 2026 3 2)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2027 1 1), etfSettlementDay := some (ymd 2027 1 3)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 0 ∧
    Core.Verdict.map (·.deductibleEurCappedTotalExactBani) (evalArt68RealSystemOnCoveredYear {
      incomeYear := 2027, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2027 1 1), etfSettlementDay := some (ymd 2027 1 3)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } }) = .value 10000 ∧
    evalArt68RealSystemOnCoveredYear {
      incomeYear := 2026, grossIncomeBani := 100000, ordinaryDeductibleBani := 0
      privateScholarshipsBani := 0, protocolExpensesBani := 0, staffSalariesBani := 0, socialExpensesBani := 0
      voluntaryPensionBani := 0, occupationalPensionBani := 0, occupationalPensionPaymentDay := none
      peppContributionBani := 0, peppPaymentDay := none
      voluntaryHealthBani := 0, profAssocDuesBani := 0, mandatoryProfOrgBani := 0, sportSubscriptionBani := 0
      personalEtfAcqBani := 10000, etfTransactionFeesBani := 0, etfPaymentDay := some (ymd 2026 3 5), etfSettlementDay := some (ymd 2026 3 4)
      etfHasArt96_sup1_IntermediaryProof := true, vehicles := [], ronNonBankInterestBani := 0, ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := false, ceiDContributionsBani := 0, ceiDEligibility := none
      bnrRateEur := some { ron4 := 50000, pos := by omega } } =
      .blocked (.conflict BlockId.conflictArt68EtfSettlementBeforePayment 6805) ∧
    -- V3 D3: Form 230 non-employer duration expiry (2-yr for 2026 -> 4,200 in 2026 & 2027, 0 in 2028; 1-yr for 2026 -> 0 in 2027/2030; missing firstYr -> blocked)
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2027, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2028, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := true } ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2030, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 0 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 25, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 26, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 0 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := none
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12303) ∧
    -- V3 D4: Private scholarship documented expenditure cap & priority over nonprofit (1,000 alone; 1,000 + NGO -> 1,000 + 3,200; 5,000 -> 4,200; none -> blocked 12302)
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) false
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 1000, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 3200
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 1000, mustRefuseUnregistered := true, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 5000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 4200, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship none false
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12302) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Complete kernel-checked V4 audit closure proof for ALL 4 remaining Form 230 findings (`B1` blocker + `D1-D3` bugs)
    from `recheck_lane_p_astra63_v4.md`:
    - `B1` (`OPANAF 103/2025` pct. 12(2)-(3), 13 & Form 230 instructions 7.2.5-7.2.7): statutory 3.5% combined ceiling
      separated from requested NGO rate (all 4 table rows + cap overflow + standalone NGO);
    - `D1` (`FC Art. 122(3)`, `CPF Art. 75`, `CPC Art. 181(2)`): weekend/holiday roll on Form 230 May 25 deadline via
      `CpfBridge.evalNextWorkingDayVerdict` (`2024`, `2029`, `2030` rolls + post-2032 calendar block);
    - `D2` (`OPANAF 103/2025` section II.2 & instructions 7.1-7.2.1): two-year Form 230 carries ONLY the registered NGO
      election into year 2, never year-1 scholarship (and refuses unregistered NGO or pure scholarship in year 2);
    - `D3` (`OPANAF 103/2025` pct. 13(a)-(b)): filed single-entity Form 230 with `none` (blank) or `> 350 bps` (`3.50%`) uses the `350 bps`
      ceiling while `some 0` stays `0`, preserving employer withholding validation (`none` and `some 360` blocked `12301`). -/
theorem case4_form230_closed :
    -- V4 B1: Mixed Form 230 table (PIT = 120,000, maxLegalCap = 4,200)
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 100
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 1200
               redirectedAmountExactBani := 2200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 2000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 100
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 2000, nonprofitRedirectedExactBani := 1200
               redirectedAmountExactBani := 3200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 300
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 3200
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 1000, nonprofitRedirectedExactBani := 3200
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 5000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 100
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 4200, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    -- V4 D1: Weekend/holiday roll on Form 230 May 25 deadline (2024 -> 2025-05-26 Mon; 2029 -> 2030-05-27 Mon; 2030 -> 2031-05-26 Mon; 2032 -> blocked)
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2025 5 26, incomeYear := 2024, form230FirstIncomeYear := some 2024
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2025 5 27, incomeYear := 2024, form230FirstIncomeYear := some 2024
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := true } ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2030 5 27, incomeYear := 2029, form230FirstIncomeYear := some 2029
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2030 5 28, incomeYear := 2029, form230FirstIncomeYear := some 2029
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 0 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2031 5 26, incomeYear := 2030, form230FirstIncomeYear := some 2030
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2031 5 27, incomeYear := 2030, form230FirstIncomeYear := some 2030
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 0 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2033 5 25, incomeYear := 2032, form230FirstIncomeYear := some 2032
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .blocked (.missing [.historicalText 139 1]) ∧
    -- V4 D2: Two-year Form 230 carries ONLY the NGO election into year 2, never year-1 scholarship
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2027, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 4200
               redirectedAmountExactBani := 4200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 100
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2027, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := true, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 1200
               redirectedAmountExactBani := 1200, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2027, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 0, mustRefuseUnregistered := true, forfeitedLateFiling := false } ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) false
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 350
      durationYears := 2, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2027, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false } =
      .value { permitted := false, scholarshipReimbursedExactBani := 0, nonprofitRedirectedExactBani := 0
               redirectedAmountExactBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    -- V4 D3: Filed single-entity Form 230 with `none` (blank) or `> 350 bps` uses `350 bps`; `some 0` stays `0`; employer option still blocks `none` / `some 360`
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := none
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 360
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4200 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 340
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 4080 ∧
    Core.Verdict.map (·.redirectedAmountExactBani) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 0
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value 0 ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 60000, requestedRateBps := none
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none
      viaEmployerWithholdingOption := true, hasWrittenEmployerAgreement := true } =
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12301) ∧
    evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := some 60000, requestedRateBps := some 360
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2026 7 1, incomeYear := 2026, form230FirstIncomeYear := none
      viaEmployerWithholdingOption := true, hasWrittenEmployerAgreement := true } =
      .blocked (.conflict BlockId.conflictArt123s1InvalidParams 12301) ∧
    -- V5 D1: Basis-point precision (175 bps = 1.75%) on D230 v1.0.9: 2,100 solo, 1,000 + 2,100 = 3,100 mixed, and 2024 filed 2025-05-26
    Core.Verdict.map (fun r => (r.scholarshipReimbursedExactBani, r.nonprofitRedirectedExactBani, r.redirectedAmountExactBani)) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 175
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value (0, 2100, 2100) ∧
    Core.Verdict.map (fun r => (r.scholarshipReimbursedExactBani, r.nonprofitRedirectedExactBani, r.redirectedAmountExactBani)) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .privateScholarship (some 1000) true
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 175
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 1, incomeYear := 2026, form230FirstIncomeYear := some 2026
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value (1000, 2100, 3100) ∧
    Core.Verdict.map (fun r => (r.scholarshipReimbursedExactBani, r.nonprofitRedirectedExactBani, r.redirectedAmountExactBani)) (evalArt123s1RedirectionOnCoveredYear {
      isSalaryOrAssimilatedArt78_82 := true, beneficiaryType := .nonprofitOrReligiousUnit
      annualSalaryPitBani := 120000, coveredPeriodSalaryPitBani := none, requestedRateBps := some 175
      durationYears := 1, beneficiaryInAnafRegistryAtPayment := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2025 5 26, incomeYear := 2024, form230FirstIncomeYear := some 2024
      viaEmployerWithholdingOption := false, hasWrittenEmployerAgreement := false }) = .value (0, 2100, 2100) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Each public rule tests its year or day first: before 2025, the first year of the stored law
    text, it is blocked with `beforeCoverage` whatever the other facts are. -/
theorem public_rules_before_2025_are_before_coverage
    (f59 : Art59Facts) (h59 : f59.evalDay < firstCoveredDay)
    (y65 : Nat) (death : Option Day) (h65 : y65 < firstCoveredIncomeYear)
    (f68 : Art68RealFacts) (h68 : f68.incomeYear < firstCoveredIncomeYear)
    (f69 : Art69EligibilityFacts) (h69 : f69.evalYear < (firstCoveredIncomeYear : Int))
    (fIp : IpIncomeFacts) (hIp : fIp.evalYear < (firstCoveredIncomeYear : Int))
    (f121 : BonusFacts) (h121 : f121.incomeYear < (firstCoveredIncomeYear : Int))
    (f123 : Art123s1RedirectionFacts) (h123 : f123.incomeYear < firstCoveredIncomeYear)
    (y125 : Nat) (partner : AssocPartnerKind) (net : Rat) (num den : Nat)
    (h125 : y125 < firstCoveredIncomeYear) :
    evalArt59PitScope f59 = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt65TaxPeriod y65 death = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt68RealSystem f68 = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt69NormEligibility f69 = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalIpIncome fIp = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt121Bonus f121 = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt123s1Redirection f123 = .blocked (.beforeCoverage firstCoveredDay) ∧
    evalArt125Association y125 partner net num den = .blocked (.beforeCoverage firstCoveredDay) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalArt59PitScope, h59]
  · simp [evalArt65TaxPeriod, h65]
  · simp [evalArt68RealSystem, h68]
  · simp [evalArt69NormEligibility, h69]
  · simp [evalIpIncome, hIp]
  · simp [evalArt121Bonus, h121]
  · simp [evalArt123s1Redirection, h123]
  · simp [evalArt125Association, h125]

/-!
## 10. Catalog Combined & Guarded Entrypoints (`Arts. 68^2, 69, 85, 118` & `Legea 202/2026` CEI)
-/

/-- One reported activity row for `Art. 69` / `Art. 69^1` income-norm eligibility and calculation,
    preserving per-activity nomenclature eligibility, ANAF county schedule evidence digest and
    1-based PDF page number (required for stored 2026 county schedules), and optional confirmed norm figures. -/
structure Art69ReportedActivity where
  scheduleSha256 : String
  schedulePage : Option Nat := none
  inNormNomenclature : Bool
  scheduleChecked : Bool
  norm : Option Art69ActivityNorm
deriving DecidableEq, Repr

/-- Single-record catalog facts combining `Art. 69` / `Art. 69^1` income-norm eligibility and
    `Art. 69` / `Art. 69^2` income-norm PIT computation with per-activity eligibility and schedule evidence. -/
structure Art69IncomeNormFacts where
  isLiberalProfession : Bool
  hasMixedNonNormActivity : Bool
  priorYearGrossBani : Nat
  priorYearBnrAnnualAvg : Option BnrRate := none
  optedRealSystemYear : Option Int := none
  requestedRevertYear : Option Int := none
  timelyRevertD212Filed : Option Bool := none
  evalYear : Int
  activities : List Art69ReportedActivity
  jan1MinimumWageBani : Option Nat := none
  totalDaysInYear : Option Nat := none
deriving Repr

/-- Art. 69 eligibility and tax calculated from declared figures. The digest and page
    record the user's reference. The calculation does not establish the PDF contents. -/
structure Art69IncomeNormResult where
  regime : IndependentRegime
  normAvailable : Bool
  scheduleSha256s : List String
  schedulePages : List (Option Nat)
  tax : Option Art69NormTaxResult
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `evalArt69NormEligibility` and `evalArt69NormTax`:
    computes nomenclature eligibility across every reported activity, preserves county schedule
    SHA-256 digests and PDF pages, enforces non-empty schedule digest and positive schedule page
    evidence for stored 2026 county schedules (`data/processed/county_norms_2026/index.json`),
    requires schedule confirmation when `.incomeNorm` applies, and validates calendar year day count. -/
def evalArt69IncomeNorm (facts : Art69IncomeNormFacts) : Verdict Art69IncomeNormResult :=
  if facts.evalYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else if facts.activities.isEmpty then
    .blocked (.conflict BlockId.conflictArt69EmptyActivities 6906)
  else if facts.evalYear == 2026 && facts.activities.any (fun a => a.scheduleSha256.isEmpty) then -- statutory-date: ANAF Norme de venit 2026 (Codul fiscal Art. 69(2))
    .blocked (.conflict 690601 690601)
  else
    let eligibility : Art69EligibilityFacts := {
      isLiberalProfession := facts.isLiberalProfession
      inNomenclatorCaen := facts.activities.all (·.inNormNomenclature)
      hasMixedNonNormActivity := facts.hasMixedNonNormActivity
      priorYearGrossBani := facts.priorYearGrossBani
      priorYearBnrAnnualAvg := facts.priorYearBnrAnnualAvg
      optedRealSystemYear := facts.optedRealSystemYear
      requestedRevertYear := facts.requestedRevertYear
      timelyRevertD212Filed := facts.timelyRevertD212Filed
      evalYear := facts.evalYear
    }
    let digests : List String := facts.activities.map (·.scheduleSha256)
    let pages : List (Option Nat) := facts.activities.map (·.schedulePage)
    (evalArt69NormEligibilityOnCoveredYearWith (.inputFact "facts_prior_year_bnr_annual_avg" []) eligibility).bind fun regime =>
      if regime == .incomeNorm then
        let incomeYear : Nat := facts.evalYear.toNat
        let expectedDays : Nat := if isLeapYear incomeYear then 366 else 365
        if facts.totalDaysInYear.any (· != expectedDays) then
          .blocked (.conflict 690501 690501)
        else if incomeYear == 2026 && facts.activities.any (fun a => a.schedulePage == some 0) then -- statutory-date: ANAF Norme de venit 2026 (Codul fiscal Art. 69(2))
          .blocked (.conflict 690601 690601)
        else if incomeYear == 2026 && facts.activities.any (fun a => a.schedulePage.isNone) then -- statutory-date: ANAF Norme de venit 2026 (Codul fiscal Art. 69(2))
          let missingPages :=
            facts.activities.zipIdx.filterMap fun (a, idx) =>
              if a.schedulePage.isNone then some (.inputFact "facts_activities_schedule_page" [idx])
              else none
          .blocked (.missing missingPages)
        else
          let confirmedNorms : List Art69ActivityNorm :=
            if facts.activities.all (fun a => a.scheduleChecked && a.norm.isSome) then
              facts.activities.filterMap (·.norm)
            else []
          (evalArt69NormTax {
            incomeYear := incomeYear
            activities := confirmedNorms
            jan1MinimumWageBani := facts.jan1MinimumWageBani
            totalDaysInYear := expectedDays
          }).map fun taxRes =>
            { regime := .incomeNorm, normAvailable := true,
              scheduleSha256s := digests, schedulePages := pages, tax := some taxRes }
      else
        .value { regime := regime, normAvailable := false,
                 scheduleSha256s := digests, schedulePages := pages, tax := none }

/-- Single-record catalog facts for `Art. 68^2` / `Art. 115(2^1)` ANRP advance & annual settlement,
    supporting `annualRealSystemPitDueBani = none` when the independent-activity annual assessment
    is still pending. -/
structure Art68s2AnrpSettlementFacts where
  operations : List AnrpOperation
  isOriginalOwnerOrHeir : Bool
  art7CriteriaMetCount : Nat
  annualRealSystemPitDueBani : Option Nat := none
deriving DecidableEq, Repr

/-- Certified unified ANRP settlement result covering both pending-assessment CEC Bank advances
    and full annual D212 settlements. -/
structure Art68s2AnrpSettlementResult where
  route : AnrpTaxRoute
  qualifiedAsIndependentActivity : Bool
  isFinalWithholdingOnly : Bool
  annualAssessmentPending : Bool
  finalWithholdingTaxExactBani : Rat
  advanceWithheldByCecBankExactBani : Rat
  annualAssessmentPitDueExactBani : Option Rat
  totalAnnualPitExactBani : Option Rat
  annualSettlementDiffExactBani : Option Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint unifying `evalArt68s2AnrpAdvance` and `evalArt68s2Anrp`:
    enforces non-empty operations, valid `Art. 7 pct. 3` criteria count (`≤ 7`), substantiation-vs-cost
    consistency, and claim-value bounds across all operations. -/
def evalArt68s2AnrpSettlement (facts : Art68s2AnrpSettlementFacts) : Verdict Art68s2AnrpSettlementResult :=
  if facts.operations.isEmpty then
    .blocked (.conflict 680201 680201)
  else if 7 < facts.art7CriteriaMetCount then
    .blocked (.conflict 70301 680202)
  else if facts.operations.any (fun op => 0 < op.documentedTotalCostBani && !op.hasExpenseSubstantiation) then
    .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 11502)
  else if facts.operations.any (fun op => op.totalClaimRightValueBani == 0 || op.totalClaimRightValueBani < op.grossPaymentBani) then
    .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 680203)
  else if !facts.isOriginalOwnerOrHeir && 4 ≤ facts.art7CriteriaMetCount && facts.annualRealSystemPitDueBani.isNone then
    let totalCecAdvance : Rat :=
      RatUtil.sumRat (facts.operations.map fun op => applyRateRat pitStandardRate (op.grossPaymentBani : Rat))
    .value {
      route := .independentActivityArt68s2
      qualifiedAsIndependentActivity := true
      isFinalWithholdingOnly := false
      annualAssessmentPending := true
      finalWithholdingTaxExactBani := 0
      advanceWithheldByCecBankExactBani := totalCecAdvance
      annualAssessmentPitDueExactBani := none
      totalAnnualPitExactBani := none
      annualSettlementDiffExactBani := none
      remittanceDayOfNextMonth := 25
    }
  else
    (evalArt68s2Anrp {
      operations := facts.operations
      isOriginalOwnerOrHeir := facts.isOriginalOwnerOrHeir
      art7CriteriaMetCount := facts.art7CriteriaMetCount
      annualRealSystemPitDueBani := facts.annualRealSystemPitDueBani.getD 0
    }).map fun res =>
      { route := res.route
        qualifiedAsIndependentActivity := res.qualifiedAsIndependentActivity
        isFinalWithholdingOnly := res.isFinalWithholdingOnly
        annualAssessmentPending := false
        finalWithholdingTaxExactBani := res.finalWithholdingTaxExactBani
        advanceWithheldByCecBankExactBani := res.advanceWithheldByCecBankExactBani
        annualAssessmentPitDueExactBani := some res.annualAssessmentPitDueExactBani
        totalAnnualPitExactBani := some res.totalAnnualPitExactBani
        annualSettlementDiffExactBani := some res.annualSettlementDiffExactBani
        remittanceDayOfNextMonth := res.remittanceDayOfNextMonth }

/-- Income category for `Art. 118(4)` real-system fiscal loss carryforward eligibility:
    only real-system independent activities, intellectual property, and agriculture/forestry/fishery
    are eligible; other categories (such as rents or norm-based activities) are excluded. -/
inductive Art118LossCategory where
  | independentActivitiesRealSystem
  | intellectualPropertyRealSystem
  | agricultureForestryFisheryRealSystem
  | excludedCategory
deriving DecidableEq, Repr

/-- Single-record catalog facts for `Art. 118` / `Art. 133(27)` loss carryforward validation. -/
structure Art118LossCarryforwardFacts where
  currentYear : Int
  incomeCategory : Art118LossCategory
  sameSourceEligible : Bool
  currentNetExactBani : Rat
  vintages : List LossVintage
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint for `Art. 118` loss carryforward: enforces covered assessment
    years (`≥ 2025`, never applying the 70% regime to pre-coverage years such as 2023), non-negative
    amounts, strict prior-year vintage chronology, `Art. 118(4)` category eligibility, and same-source
    eligibility. -/
def evalArt118LossCarryforwardValidated (facts : Art118LossCarryforwardFacts) : Verdict Art118LossResult :=
  if facts.currentYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else if facts.currentNetExactBani < 0 || facts.vintages.any (fun v => decide (v.remainingExactBani < 0)) then
    .blocked (.conflict 118041 118041)
  else if !(facts.vintages.all fun v => decide (v.originYear < facts.currentYear)) then
    .blocked (.conflict 11804 11804)
  else
    let eligibleVintages : List LossVintage :=
      if facts.sameSourceEligible && facts.incomeCategory != .excludedCategory then
        facts.vintages
      else []
    .value (evalArt118LossCarryforward facts.currentYear facts.currentNetExactBani eligibleVintages)

/-- Single-record catalog entrypoint for `Art. 85` short-term room rental enforcing that platform
    commission retained cannot exceed pre-commission gross receipts (`Art. 85(1)`), after year coverage. -/
def evalArt85ShortTermRoomsValidated (facts : Art85ShortTermFacts) : Verdict ShortTermAccommResult :=
  if facts.incomeYear < firstCoveredIncomeYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let commissionExceedsReceipts : Bool :=
      match facts.grossReceiptsBani, facts.platformCommissionRetainedBani with
      | some gross, some comm => decide (gross < comm)
      | _, _ => false
    if commissionExceedsReceipts then
      .blocked (.conflict 8501 8501)
    else
      match evalArt85ShortTermRooms facts with
      | .blocked (.missing keys) =>
          let remap (k : FactKey) : FactKey :=
            if k == factKeyArt85TourismOperator then .inputFact "facts_is_art68_sup3_tourism_operator" []
            else if k == factKeyArt85RoomsCount then .inputFact "facts_rooms_count" []
            else if k == factKeyArt83RoomLimitPassedEarlier then .inputFact "facts_room_limit_passed_earlier" []
            else if k == factKeyArt83YearlyStayDays then .inputFact "facts_longest_yearly_stay_days" []
            else if k == factKeyArt85AnnualIncomeNorm then .inputFact "facts_annual_norm_income_lei" []
            else if k == factKeyArt83ContinuousStayDays then .inputFact "facts_max_continuous_days_single_guest" []
            else if k == factKeyArt85GrossReceipts then .inputFact "facts_gross_receipts_lei" []
            else if k == factKeyArt85PlatformCommission then .inputFact "facts_platform_commission_retained_lei" []
            else k
          .blocked (.missing (keys.map remap))
      | v => v

/-- Single-record catalog entrypoint for `Legea 202/2026` CEI contribution enforcing adult holder
    age bounds (`18 ≤ age ≤ 120`, `Codul civil Art. 38`) and that a positive prior-employer monthly
    deduction proof requires a mid-month change of primary employer (`Legea 202/2026 Art. 19 pct. 7`
    / `Art. 78(2)(a)(vii)`), after effective-date coverage. -/
def evalCeiAccountContribution (facts : CeiContributionFacts) : Verdict CeiContributionResult :=
  if facts.evalDay < law202_2026_effDay then
    .blocked (.beforeCoverage law202_2026_effDay)
  else if facts.holderAgeYears < 18 || 120 < facts.holderAgeYears then
    .blocked (.conflict 202041 202051)
  else if !facts.changedPrimaryEmployerMidMonth && facts.priorEmployerMonthDeductionProofBani.any (0 < ·) then
    .blocked (.conflict BlockId.conflictCeiMissingPriorEmployerProof 2021908)
  else
    evalCeiContribution facts

/-- Sanity and regression properties for the combined catalog entrypoints in `PitSscResidual`:
    `Art. 69` per-activity nomenclature eligibility, schedule SHA-256 evidence, and confirmation guard;
    `Art. 68^2` ANRP criteria-count (`≤ 7`), non-empty operations, pending-assessment advance (`day = 25`),
    and substantiation conflict; `Art. 118` pre-coverage rejection of 2023, same-source and category
    exclusions (`5,000 lei` unrelated loss offsets `0`), and origin-year chronology guard; `Art. 85`
    commission-vs-receipts guard; and CEI holder age (`< 18`) and mid-month guards. -/
theorem pit_ssc_residual_combined_catalog_sanity :
    let normOk : Art69ActivityNorm :=
      { publishedAnnualNormBani := 5000000, activeDaysInYear := 365,
        correctionFactorNum := 1, correctionFactorDen := 1 }
    (match evalArt69IncomeNorm {
        isLiberalProfession := false, hasMixedNonNormActivity := false
        priorYearGrossBani := 0, evalYear := 2026
        activities := [{ scheduleSha256 := "sha-cj", schedulePage := some 1, inNormNomenclature := true,
                         scheduleChecked := true, norm := some normOk }]
      } with
     | .value r =>
         r.regime == .incomeNorm && r.normAvailable && r.scheduleSha256s == ["sha-cj"] &&
         r.schedulePages == [some 1] &&
         (match r.tax with | some t => t.annualPitExactBani == 500000 | none => false)
     | _ => false) = true ∧
    evalArt69IncomeNorm {
      isLiberalProfession := false, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, evalYear := 2026
      activities := [{ scheduleSha256 := "", schedulePage := some 1, inNormNomenclature := true,
                       scheduleChecked := true, norm := some normOk }]
    } = .blocked (.conflict 690601 690601) ∧
    evalArt69IncomeNorm {
      isLiberalProfession := false, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, evalYear := 2026
      activities := [{ scheduleSha256 := "sha-cj", schedulePage := none, inNormNomenclature := true,
                       scheduleChecked := true, norm := some normOk }]
    } = .blocked (.missing [.inputFact "facts_activities_schedule_page" [0]]) ∧
    evalArt69IncomeNorm {
      isLiberalProfession := false, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, evalYear := 2026
      activities := [{ scheduleSha256 := "sha-cj", schedulePage := some 0, inNormNomenclature := true,
                       scheduleChecked := true, norm := some normOk }]
    } = .blocked (.conflict 690601 690601) ∧
    (match evalArt69IncomeNorm {
        isLiberalProfession := false, hasMixedNonNormActivity := false
        priorYearGrossBani := 0, evalYear := 2025
        activities := [{ scheduleSha256 := "", schedulePage := none, inNormNomenclature := true,
                         scheduleChecked := true, norm := some normOk }]
      } with
     | .value r =>
         r.regime == .incomeNorm && r.normAvailable &&
         (match r.tax with | some t => t.annualPitExactBani == 500000 | none => false)
     | _ => false) = true ∧
    (match evalArt69IncomeNorm {
        isLiberalProfession := false, hasMixedNonNormActivity := false
        priorYearGrossBani := 0, evalYear := 2026
        activities := [
          { scheduleSha256 := "sha-cj", schedulePage := some 1, inNormNomenclature := true,
            scheduleChecked := true, norm := some normOk },
          { scheduleSha256 := "sha-tm", schedulePage := none, inNormNomenclature := false,
            scheduleChecked := false, norm := none }
        ]
      } with
     | .value r =>
         r.regime == .mandatoryRealSystem && !r.normAvailable &&
         r.scheduleSha256s == ["sha-cj", "sha-tm"] && r.schedulePages == [some 1, none] && r.tax == none
     | _ => false) = true ∧
    evalArt69IncomeNorm {
      isLiberalProfession := false, hasMixedNonNormActivity := false
      priorYearGrossBani := 0, evalYear := 2026
      activities := [{ scheduleSha256 := "sha-cj", schedulePage := some 1, inNormNomenclature := true,
                       scheduleChecked := false, norm := none }]
    } = .blocked (.conflict BlockId.conflictArt69EmptyActivities 6906) ∧
    (match evalArt68s2AnrpSettlement {
        operations := [{ grossPaymentBani := 1000000, totalClaimRightValueBani := 2000000,
                         documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
        isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 4, annualRealSystemPitDueBani := none
      } with
     | .value r =>
         r.annualAssessmentPending && r.advanceWithheldByCecBankExactBani == 100000 &&
         r.annualAssessmentPitDueExactBani == none && r.remittanceDayOfNextMonth == 25
     | _ => false) = true ∧
    evalArt68s2AnrpSettlement {
      operations := []
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 4
    } = .blocked (.conflict 680201 680201) ∧
    evalArt68s2AnrpSettlement {
      operations := [{ grossPaymentBani := 1000000, totalClaimRightValueBani := 2000000,
                       documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 8
    } = .blocked (.conflict 70301 680202) ∧
    evalArt68s2AnrpSettlement {
      operations := [{ grossPaymentBani := 1000000, totalClaimRightValueBani := 2000000,
                       documentedTotalCostBani := 500000, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 2
    } = .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 11502) ∧
    evalArt68s2AnrpSettlement {
      operations := [{ grossPaymentBani := 1000000, totalClaimRightValueBani := 500000,
                       documentedTotalCostBani := 0, hasExpenseSubstantiation := false }]
      isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 2
    } = .blocked (.conflict BlockId.conflictArt116InvalidAnrpClaim 680203) ∧
    evalArt118LossCarryforwardValidated {
      currentYear := 2023, incomeCategory := .independentActivitiesRealSystem
      sameSourceEligible := true, currentNetExactBani := 1000000
      vintages := [{ originYear := 2022, remainingExactBani := 500000, isDefinitiveTransitionalLoss := false }]
    } = .blocked (.beforeCoverage firstCoveredDay) ∧
    (match evalArt118LossCarryforwardValidated {
        currentYear := 2026, incomeCategory := .independentActivitiesRealSystem
        sameSourceEligible := false, currentNetExactBani := 1000000
        vintages := [{ originYear := 2025, remainingExactBani := 500000, isDefinitiveTransitionalLoss := false }]
      } with
     | .value r => r.lossOffsetUsedExactBani == 0 && r.recalculatedNetExactBani == 1000000
     | _ => false) = true ∧
    (match evalArt118LossCarryforwardValidated {
        currentYear := 2026, incomeCategory := .excludedCategory
        sameSourceEligible := true, currentNetExactBani := 1000000
        vintages := [{ originYear := 2025, remainingExactBani := 500000, isDefinitiveTransitionalLoss := false }]
      } with
     | .value r => r.lossOffsetUsedExactBani == 0 && r.recalculatedNetExactBani == 1000000
     | _ => false) = true ∧
    evalArt118LossCarryforwardValidated {
      currentYear := 2026, incomeCategory := .independentActivitiesRealSystem
      sameSourceEligible := true, currentNetExactBani := 1000000
      vintages := [{ originYear := 2026, remainingExactBani := 200000, isDefinitiveTransitionalLoss := false }]
    } = .blocked (.conflict 11804 11804) ∧
    evalArt85ShortTermRoomsValidated {
      incomeYear := 2026, roomsCount := some 2, maxContinuousDaysSingleGuest := some 10
      isArt68_sup3_TourismOperator := some false, grossReceiptsBani := some 100000
      platformCommissionRetainedBani := some 200000
    } = .blocked (.conflict 8501 8501) ∧
    evalCeiAccountContribution {
      evalDay := ymd 2027 2 1, accountType := .ceiD, contributor := .holderEmployeePrimaryJob
      contributionBani := 50000, holderAgeYears := 17, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := none
      monthlyBaseSalaryBani := 500000, other33PctBenefitsUsedBani := 0
    } = .blocked (.conflict 202041 202051) ∧
    evalCeiAccountContribution {
      evalDay := ymd 2027 2 1, accountType := .ceiD, contributor := .holderEmployeePrimaryJob
      contributionBani := 50000, holderAgeYears := 40, hasOpenedPensionRights := false
      hasJustifyingDocument := true, hasEmployerContractOrInternalRule := none
      changedPrimaryEmployerMidMonth := false, priorEmployerMonthDeductionProofBani := some 10000
      monthlyBaseSalaryBani := 500000, other33PctBenefitsUsedBani := 0
    } = .blocked (.conflict BlockId.conflictCeiMissingPriorEmployerProof 2021908) := by
  decide +kernel

end RoFiscal.Articles.PitSscResidual
