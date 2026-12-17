-- ABOUTME: Blind Formalizer A specification for Tier 3 Lane P (Title IV PIT & Title V SSC computational residue + Legea 202/2026 CEI).
-- ABOUTME: Pins all 256 active nodes across 42 Fiscal Code articles (T05/T06) and enforces the 2027-01-01 CEI-S/CEI-D statutory effective-date gate.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.Generated.CF.T06
import RoFiscal.BatchC.Provenance

namespace RoFiscal.L2.PitSscResidual_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 Digests Pinned Against `T05`/`T06`)

Pins ALL 256 active statutory nodes across all 42 covered Fiscal Code articles:
- Title IV (`RoFiscal.Generated.CF.T05.tree`): 30 articles, 182 active nodes
  (`Arts. 59, 62, 63, 64, 65, 68, 68^1, 68^2, 68^3, 69, 69^1, 69^2, 72, 72^1, 73,`
  `84, 84^1, 85, 118, 121, 122, 123, 123^1, 124, 125, 126, 128, 129, 130, 131`)
- Title V (`RoFiscal.Generated.CF.T06.tree`): 12 articles, 74 active nodes
  (`Arts. 136, 137, 150, 151, 153, 174, 174^1, 180, 182^1, 216, 218, 220^8`)
- Deferred 2027 standalone law `Legea 202/2026` (CEI-S / CEI-D accounts) verified against
  `RoFiscal.BatchC.Provenance.batchCSuppActPins`.
-/

/-- Local freshness verifier against an `ATree` (exact structural check matching L1 `citeFresh`). -/
def citeFreshIn (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- All 182 active Title IV (`T05`) nodes covered by `PitSscResidual_SpecA`. -/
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

/-- All 74 active Title V (`T06`) nodes covered by `PitSscResidual_SpecA`. -/
def pitSscResidual_t06_cites : List Cite := [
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
  { art := 22008, para :=  400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }, -- Art. 220^8(4)
  { art := 22008, para :=  500, textSha := 0xfd8f21308614d34a8402413bbdc476c74f6edd8bcc8392bc0c05ef84c801e5e0 }, -- Art. 220^8(5)
  { art := 22008, para :=  600, textSha := 0xac19dda5d5d9b8cba34ce8c02d4487c819a35ebfa706d8eb8d6649ca4ba27215 }, -- Art. 220^8(6)
  { art := 22008, para :=  700, textSha := 0x6e61a3e67d1bba0ee03057fec4e80300a08ea03bb8c1c107e1119e501847c831 }  -- Art. 220^8(7)
]

/-- Complete 256-node provenance pin table for `PitSscResidual_SpecA` (42 Fiscal Code articles). -/
def pitSscResidual_specA_cites : List Cite :=
  pitSscResidual_t05_cites ++ pitSscResidual_t06_cites

/-- Raw HTML SHA-256 digest of `Legea nr. 202/2026` (Monitorul Oficial nr. 865 / 2026-10-15, doc 315218). -/
def legea202_2026_sha256 : Nat :=
  0x05ac5e90e5d9259a1cf27c6d9da1ec0591c411eba601c3b1409f6d07f19ff2e9

/-- Statutory entry-into-force date of `Legea nr. 202/2026` (`Arts. 18 & 20`: 1 January 2027). -/
def legea202_2026_effDay : Day := ymd 2027 1 1

private def uniqueKeys {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueKeys xs

private def distinctList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => let r := distinctList xs; if r.contains x then r else x :: r

/-- Exact structural counts: 256 active nodes = 182 T05 + 74 T06 across 42 distinct articles (30 T05 + 12 T06). -/
theorem pitSscResidual_specA_cites_count :
    pitSscResidual_specA_cites.length = 256 ∧
    pitSscResidual_t05_cites.length = 182 ∧
    pitSscResidual_t06_cites.length = 74 ∧
    (distinctList (pitSscResidual_t05_cites.map (·.art))).length = 30 ∧
    (distinctList (pitSscResidual_t06_cites.map (·.art))).length = 12 ∧
    (distinctList (pitSscResidual_specA_cites.map (·.art))).length = 42 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 182 T05 cites and 74 T06 cites is live,
    unrepealed, uneliminated, digest-identical to `T05.tree`/`T06.tree`, with unique `(art, para)` keys. -/
theorem pitSscResidual_specA_cites_fresh :
    pitSscResidual_t05_cites.all (citeFreshIn RoFiscal.Generated.CF.T05.tree) = true ∧
    pitSscResidual_t06_cites.all (citeFreshIn RoFiscal.Generated.CF.T06.tree) = true ∧
    uniqueKeys (pitSscResidual_specA_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control (T05): mutating any pinned Title IV digest immediately fails `citeFreshIn`. -/
theorem pitSscResidual_specA_cites_catches_mutation_t05 :
    citeFreshIn RoFiscal.Generated.CF.T05.tree
      { art := 6400, para := 100, textSha := 12345 } = false := by
  decide +kernel

/-- Negative control (T06): mutating any pinned Title V digest immediately fails `citeFreshIn`. -/
theorem pitSscResidual_specA_cites_catches_mutation_t06 :
    citeFreshIn RoFiscal.Generated.CF.T06.tree
      { art := 18201, para := 400, textSha := 67890 } = false := by
  decide +kernel

/-- Provenance proof for `Legea nr. 202/2026` against `RoFiscal.BatchC.Provenance.batchCSuppActPins`. -/
theorem legea202_2026_provenance_verified :
    (RoFiscal.BatchC.Provenance.batchCSuppActPins.any fun p =>
      p.actId == "legea_202_2026" && p.rawSha256 == legea202_2026_sha256) = true := by
  decide +kernel

/-!
## 2. Core Rational Helpers, Statutory Rates & Typed Blocker Identifiers
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Nonnegative rational clamp `max(0, x)`. -/
def ratNonneg (x : Rat) : Rat :=
  if x ≤ 0 then 0 else x

/-- Exact rational rate application. -/
def applyRateRat (r : Rate) (base : Rat) : Rat :=
  base * r.toRat

/-- Convert whole EUR to exact RON bani using a 4-decimal BNR rate (`ron4 / 10000` RON/EUR = `ron4 / 100` bani/EUR). -/
def eurWholeToBaniRat (eurWhole : Nat) (rate : BnrRate) : Rat :=
  ((eurWhole * rate.ron4 : Nat) : Rat) / 100

/-- Art. 64(1): standard 10% personal income tax rate. -/
def pitStandardRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 123(1^2): 16% annual tax rate on Art. 119 net capital gain (2026). -/
def capGainAnnualRate : Rate := { num := 16, den := 100, den_pos := by omega }

/-- Art. 68(5)(a): 5% private scholarship deduction cap. -/
def scholarshipCapRate : Rate := { num := 5, den := 100, den_pos := by omega }

/-- Art. 68(5)(b): 2% protocol deduction cap. -/
def protocolCapRate : Rate := { num := 2, den := 100, den_pos := by omega }

/-- Art. 68(5)(c): 5% social expense deduction cap over staff salaries. -/
def socialExpenseCapRate : Rate := { num := 5, den := 100, den_pos := by omega }

/-- Art. 68(5)(q): 5% mandatory professional organization contribution cap over gross income. -/
def profOrgCapRate : Rate := { num := 5, den := 100, den_pos := by omega }

/-- Art. 68(7)(k): 50% mixed-use passenger vehicle expense cap. -/
def vehicleMixedCapRate : Rate := { num := 50, den := 100, den_pos := by omega }

/-- Art. 68^3(2) & Art. 85(2): 30% flat expense deduction for short-term accommodation / 1-7 rooms. -/
def shortTermAccommDedRate : Rate := { num := 30, den := 100, den_pos := by omega }

/-- Art. 72(2) & Art. 72^1(1): 40% flat expense deduction for intellectual property income. -/
def ipFlatDedRate : Rate := { num := 40, den := 100, den_pos := by omega }

/-- Art. 84(3), (7) & Art. 84^1(3): 20% flat expense deduction for rental & agricultural lease income. -/
def rentalFlatDedRate : Rate := { num := 20, den := 100, den_pos := by omega }

/-- Art. 118(4), (7): 70% annual cap on carried-forward fiscal losses. -/
def lossCarryforwardCapRate : Rate := { num := 70, den := 100, den_pos := by omega }

/-- Art. 123^1(1): maximum 3.5% (`35/1000`) NGO / cult / scholarship tax redirection rate. -/
def ngoRedirectionMaxRate : Rate := { num := 35, den := 1000, den_pos := by omega }

/-- Art. 121(1), Art. 151(14), Art. 174(17): statutory upper bound of 10% early-payment bonification. -/
def bonificationMaxRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 138(a): 25% CAS rate. -/
def casRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 156: 10% CASS rate. -/
def cassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 182^1(4)(a): 25% first tranche at D212 filing for dependant optional CASS. -/
def dependantCassTranche1Rate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 182^1(4)(b): 75% second tranche by 25 May next year for dependant optional CASS. -/
def dependantCassTranche2Rate : Rate := { num := 75, den := 100, den_pos := by omega }

/-- Legea 202/2026 Art. 19 pct. 13 (new Art. 96^2): 10% final withholding on CEI-D withdrawals (from 2027-01-01). -/
def ceiDWithdrawalRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Legea 202/2026 Art. 19 pct. 16 (Art. 142(aa^1)): 33% monthly base salary cap for employer benefits incl. CEI-D. -/
def ceiDEmployerCeilingRate : Rate := { num := 33, den := 100, den_pos := by omega }

/-- Unresolved statutory cross-reference ID: Art. 68(5)(n) FX interest cap pointing to repealed Art. 27(7)(b). -/
def unresolvedRefIdArt68_5_n : Nat := 680514

/-- Out-of-scope ID: `Legea nr. 202/2026` CEI-S / CEI-D provisions evaluated before `2027-01-01`. -/
def outOfScopeIdCeiNotYetInForce : Nat := 2022026

/-- Out-of-scope ID: Art. 85 short-term room rental exceeded 7 rooms (reclassified to Art. 68^3). -/
def outOfScopeIdArt85Over7Rooms : Nat := 850107

/-- Conflict IDs for mutually contradictory input facts. -/
def conflictIdArt65DeathOutsideYear : Nat := 650201
def conflictIdArt69ZeroYearDays : Nat := 690501
def conflictIdArt85ZeroRooms : Nat := 850100
def conflictIdArt121RateOver10Pct : Nat := 121010
def conflictIdArt122InvalidDays : Nat := 122050
def conflictIdArt123_1RateOver35 : Nat := 123011
def conflictIdArt123_1DurationInvalid : Nat := 123012
def conflictIdArt123_1DuplicateSource : Nat := 123018
def conflictIdArt124ZeroOwnersOrDen : Nat := 124001
def conflictIdArt151InvalidMonths : Nat := 151030
def conflictIdArt182_1ZeroDependants : Nat := 182010
def conflictIdCeiSEmployerContribution : Nat := 202031

/-!
## 3. Title IV General Rules (`Arts. 59, 62, 63, 64, 65`)
-/

/-- Taxpayer residence / nexus category under `Art. 59(1)-(7)`. -/
inductive TaxResidenceStatus where
  | roDomiciled
  | foreignResidentVitalInterests (hasDttResidenceCert : Bool)
  | foreignResidentOver183Days
  | roDomiciledMovedToDttState (changeDay : Day) (hasForeignResidenceCert : Bool)
  | roDomiciledMovedToNonDttState (changeYear : Nat)
  | nonResidentPfaViaPE
  | nonResidentDependentInRO
  | nonResidentOtherRoSource
deriving DecidableEq, Repr

/-- Territorial scope outcome under `Art. 59`. -/
inductive PitScopeOutcome where
  | worldwide
  | roSourceOnly
  | peAttributableNetOnly
  | roDependentNetOnly
  | dttGoverns
deriving DecidableEq, Repr

/-- Input facts for `Art. 59` PIT territorial scope evaluation (zero field defaults). -/
structure Art59Facts where
  status : TaxResidenceStatus
  evalDay : Day
  evalYear : Nat
deriving DecidableEq, Repr

/-- `Art. 59(1)-(7)`: Determine PIT territorial scope, including the 3-year worldwide tail
    after a Romanian-domiciled individual moves residence to a non-DTT state (`Art. 59(7)`),
    DTT supremacy for vital-interest foreign residents (`Art. 59(3)`), and residence certificate proof (`Art. 59(5)-(6)`). -/
def evalArt59PitScope (f : Art59Facts) : Verdict PitScopeOutcome :=
  match f.status with
  | .roDomiciled => .value .worldwide
  | .foreignResidentVitalInterests hasDttCert =>
      if hasDttCert then .value .dttGoverns else .value .worldwide
  | .foreignResidentOver183Days => .value .worldwide
  | .roDomiciledMovedToDttState changeDay hasForeignCert =>
      if f.evalDay < changeDay then .value .worldwide
      else if hasForeignCert then .value .roSourceOnly
      else .value .worldwide
  | .roDomiciledMovedToNonDttState changeYear =>
      if f.evalYear ≤ changeYear + 3 then .value .worldwide
      else .value .roSourceOnly
  | .nonResidentPfaViaPE => .value .peAttributableNetOnly
  | .nonResidentDependentInRO => .value .roDependentNetOnly
  | .nonResidentOtherRoSource => .value .roSourceOnly

/-- Complete 27-letter non-taxable income catalogue of `Art. 62` (`a)` through `z)`, including `o^1)`). -/
inductive Art62Letter where
  | litA  -- a) special-purpose state/local/social budget allowances & support
  | litB  -- b) temporary work incapacity allowances for non-salaried individuals
  | litC  -- c) maternal risk, maternity, child-raising, sick-child & oncology care allowances
  | litD  -- d) statutory rewards from public funds
  | litE  -- e) movable waste collection proceeds under state-funded national programs
  | litF  -- f) personal-patrimony waste proceeds (excluding ferrous/non-ferrous metals & alloys)
  | litG  -- g) insurance indemnities & insured sums (excluding insurance-contract gains)
  | litH  -- h) material and moral damages paid to an individual for suffered prejudice
  | litI  -- i) public-utility expropriation compensation
  | litJ  -- j) natural calamity, disability, or death indemnities
  | litK  -- k) war-invalid/orphan/widow pensions & mission disability/death pensions
  | litL  -- l) sponsorships or patronage (mecenat) received under law
  | litM  -- m) personal property transfers (other than securities / investment gold gains)
  | litN  -- n) conscript, cadet, military-student & defense-sector allowances
  | litO  -- o) institutionalized study/training scholarships
  | litO1 -- o^1) vocational/technical/dual-education scholarships, prizes, housing/meals/gear
  | litP  -- p) inheritances and donations (with Art. 111 rules for real estate)
  | litQ  -- q) diplomatic/consular mission official income (subject to reciprocity)
  | litR  -- r) net FX income of Romanian diplomatic/consular/cultural staff abroad
  | litS  -- s) international-organization officials' official income (confirmed by MAE)
  | litT  -- t) foreign press correspondents in RO (subject to reciprocity)
  | litU  -- u) statutory subsidies for asset acquisition
  | litV  -- v) statutory benefits for persons with disabilities & war veterans/invalids/widows
  | litW  -- w) Olympic/World/European championship sports prizes & representative-team bonuses
  | litX  -- x) pupil/student domestic & international competition prizes & travel/lodging rights
  | litY  -- y) state housing-savings collective-system bonus (OUG 99/2006)
  | litZ  -- z) other non-taxable income specified per income category
deriving DecidableEq, Repr

/-- Explicit enumeration of all 27 letters of `Art. 62`. -/
def allArt62Letters : List Art62Letter := [
  .litA, .litB, .litC, .litD, .litE, .litF, .litG, .litH, .litI, .litJ,
  .litK, .litL, .litM, .litN, .litO, .litO1, .litP, .litQ, .litR, .litS,
  .litT, .litU, .litV, .litW, .litX, .litY, .litZ
]

/-- Conditions governing statutory carve-outs within `Art. 62` (`f, g, m, q, s, t`). -/
structure Art62QualificationFacts where
  letter : Art62Letter
  isFerrousOrNonFerrousMetalScrap : Bool
  isInsuranceContractGain : Bool
  isSecuritiesOrGoldGain : Bool
  hasReciprocity : Bool
  hasMaeConfirmation : Bool
deriving DecidableEq, Repr

/-- `Art. 62`: Evaluate whether a receipt qualifies as non-taxable under its cited `Art. 62` letter,
    respecting every explicit statutory carve-out and reciprocity/confirmation requirement. -/
def isArt62NonTaxable (f : Art62QualificationFacts) : Bool :=
  match f.letter with
  | .litF => !f.isFerrousOrNonFerrousMetalScrap
  | .litG => !f.isInsuranceContractGain
  | .litM => !f.isSecuritiesOrGoldGain
  | .litQ => f.hasReciprocity
  | .litS => f.hasMaeConfirmation
  | .litT => f.hasReciprocity
  | _ => true

/-- `Art. 63` fiducie event classification. -/
inductive FiducieEvent where
  | transferConstituentToFiduciary (bothTitleIVTaxpayers : Bool)
  | fiduciaryRemuneration (isNotaryOrLawyer : Bool) (remunerationBani : Nat)
  | trustAdministration (incomeBani : Nat) (constituentPriorLossBani : Nat)
  | transferFiduciaryToBeneficiary (beneficiaryIsConstituent : Bool) (appraisedValueBani : Nat) (fiduciaryLossBani : Nat)
deriving DecidableEq, Repr

/-- `Art. 63` PIT treatment outcome for a fiducie event. -/
structure Art63Result where
  taxableBaseBani : Rat
  pitDueBani : Rat
  lossesDefinitiveAndNonDeductible : Bool
  fiduciaryFulfillsConstituentObligations : Bool
  taxedAsOtherSourcesCapX : Bool
deriving DecidableEq, Repr

/-- `Art. 63(1)-(4)`: Evaluate PIT consequences of fiducie transfers, remuneration, and administration.
    Note: Constituent losses (`Art. 63(3)`) and fiduciary administration losses (`Art. 63(4)`) are
    definitive and NEVER deductible; transfer back to the constituent as beneficiary is non-taxable. -/
def evalArt63Fiducie (ev : FiducieEvent) : Art63Result :=
  match ev with
  | .transferConstituentToFiduciary _ =>
      { taxableBaseBani := 0
        pitDueBani := 0
        lossesDefinitiveAndNonDeductible := false
        fiduciaryFulfillsConstituentObligations := false
        taxedAsOtherSourcesCapX := false }
  | .fiduciaryRemuneration _ rem =>
      let base : Rat := (rem : Rat)
      { taxableBaseBani := base
        pitDueBani := applyRateRat pitStandardRate base
        lossesDefinitiveAndNonDeductible := false
        fiduciaryFulfillsConstituentObligations := false
        taxedAsOtherSourcesCapX := false }
  | .trustAdministration inc _ =>
      let base : Rat := (inc : Rat)
      { taxableBaseBani := base
        pitDueBani := applyRateRat pitStandardRate base
        lossesDefinitiveAndNonDeductible := true
        fiduciaryFulfillsConstituentObligations := true
        taxedAsOtherSourcesCapX := false }
  | .transferFiduciaryToBeneficiary isConstituent appraised _ =>
      if isConstituent then
        { taxableBaseBani := 0
          pitDueBani := 0
          lossesDefinitiveAndNonDeductible := true
          fiduciaryFulfillsConstituentObligations := false
          taxedAsOtherSourcesCapX := false }
      else
        let base : Rat := (appraised : Rat)
        { taxableBaseBani := base
          pitDueBani := applyRateRat pitStandardRate base
          lossesDefinitiveAndNonDeductible := true
          fiduciaryFulfillsConstituentObligations := false
          taxedAsOtherSourcesCapX := true }

/-- `Art. 64(1)`: Standard 10% PIT on nonnegative taxable base. -/
def art64StandardPit (taxableBaseBani : Rat) : Rat :=
  applyRateRat pitStandardRate (ratNonneg taxableBaseBani)

/-- `Art. 65(1)-(2)`: Tax period boundaries (shortened upon taxpayer death during the fiscal year). -/
structure Art65PeriodResult where
  startDay : Day
  endDayIncl : Day
  isShortenedByDeath : Bool
deriving DecidableEq, Repr

/-- `Art. 65(1)-(2)`: Compute the taxable period for `taxYear`, shortened to `deathDay` if death
    occurs within `taxYear`. Rejects contradictory death dates outside `taxYear`. -/
def evalArt65TaxPeriod (taxYear : Nat) (deathDay : Option Day) : Verdict Art65PeriodResult :=
  let jan1 := ymd (taxYear : Int) 1 1
  let dec31 := ymd (taxYear : Int) 12 31
  match deathDay with
  | none =>
      .value { startDay := jan1, endDayIncl := dec31, isShortenedByDeath := false }
  | some dd =>
      if dd < jan1 || dec31 < dd then
        .blocked (.conflict conflictIdArt65DeathOutsideYear 6502)
      else
        .value { startDay := jan1, endDayIncl := dd, isShortenedByDeath := true }

/-!
## 4. Title IV Independent Activities Residual (`Arts. 68, 68^1, 68^2, 68^3, 69, 69^1, 69^2`)
-/

/-- Input facts for `Art. 68(5)-(7)` limited-deductibility cap computation (zero defaults). -/
structure Art68DeductionCapFacts where
  grossIncomeBani : Nat
  fullyDeductibleOtherExpensesBani : Nat
  privateScholarshipsBani : Nat          -- Art. 68(5)(a): <= 5% of Art. 68(6) base
  protocolExpensesBani : Nat             -- Art. 68(5)(b): <= 2% of Art. 68(6) base
  staffSalariesBani : Nat
  socialExpensesBani : Nat               -- Art. 68(5)(c): <= 5% of staff salaries
  voluntaryPensionBani : Nat             -- Art. 68(5)(g): <= EUR 400/yr
  occupationalPensionBani : Nat          -- Art. 68(5)(g^1): <= EUR 400/yr
  peppContributionBani : Nat             -- Art. 68(5)(g^2): <= EUR 400/yr
  voluntaryHealthBani : Nat              -- Art. 68(5)(h): <= EUR 400/yr
  profAssocDuesBani : Nat                -- Art. 68(5)(p): <= EUR 4,000/yr
  mandatoryProfOrgBani : Nat             -- Art. 68(5)(q): <= 5% of gross
  gymSubscriptionBani : Nat              -- Art. 68(5)(r): <= EUR 100/yr (CAEN 9311-9313)
  personalEtfAcqBani : Nat               -- Art. 68(5)(s): <= EUR 400/yr (via Art. 96^1 entities)
  vehicleExpensesBani : Nat              -- Art. 68(5)(j) & (7)(k): 50% unless exclusive/exempt
  vehicleExclusiveOrExempt : Bool
  ronNonBankInterestBani : Nat           -- Art. 68(5)(n): capped at BNR reference rate amount
  ronNonBankBnrCapBani : Nat
  hasFxNonBankInterest : Bool            -- Art. 68(5)(n): points to repealed Art. 27(7)(b)!
  bnrRateEur : Option BnrRate            -- Required if any EUR-denominated cap is exercised
deriving Repr

/-- Output of `Art. 68(5)-(7)` limited-deduction cap engine. -/
structure Art68DeductionResult where
  art68_6BaseBani : Rat
  deductibleScholarshipsBani : Rat
  deductibleProtocolBani : Rat
  deductibleSocialBani : Rat
  deductibleEurCappedTotalBani : Rat
  deductibleMandatoryProfOrgBani : Rat
  deductibleVehicleBani : Rat
  deductibleRonInterestBani : Rat
  totalDeductibleBani : Rat
  netIncomeBani : Rat
deriving DecidableEq, Repr

/-- `Art. 68(1), (5), (6), (7)`: Compute limited-deductibility caps and net independent income.
    Blocks with `.unresolvedRef` when FX non-bank loan interest triggers repealed `Art. 27(7)(b)`,
    and blocks with `.missing [.bnrFixingCloseFY]` when a EUR cap is exercised without a BNR rate. -/
def evalArt68DeductionCaps (f : Art68DeductionCapFacts) : Verdict Art68DeductionResult :=
  if f.hasFxNonBankInterest then
    .blocked (.unresolvedRef unresolvedRefIdArt68_5_n)
  else
    let needsEurRate : Bool :=
      f.voluntaryPensionBani > 0 || f.occupationalPensionBani > 0 ||
      f.peppContributionBani > 0 || f.voluntaryHealthBani > 0 ||
      f.profAssocDuesBani > 0 || f.gymSubscriptionBani > 0 ||
      f.personalEtfAcqBani > 0
    match f.bnrRateEur with
    | none =>
        if needsEurRate then .blocked (.missing [.bnrFixingCloseFY])
        else
          let gross : Rat := (f.grossIncomeBani : Rat)
          let otherDed : Rat := (f.fullyDeductibleOtherExpensesBani : Rat)
          let base6 : Rat := ratNonneg (gross - otherDed)
          let dSchol := ratMin (f.privateScholarshipsBani : Rat) (applyRateRat scholarshipCapRate base6)
          let dProto := ratMin (f.protocolExpensesBani : Rat) (applyRateRat protocolCapRate base6)
          let dSocial := ratMin (f.socialExpensesBani : Rat) (applyRateRat socialExpenseCapRate (f.staffSalariesBani : Rat))
          let dProfOrg := ratMin (f.mandatoryProfOrgBani : Rat) (applyRateRat profOrgCapRate gross)
          let dVeh := if f.vehicleExclusiveOrExempt then (f.vehicleExpensesBani : Rat)
                      else applyRateRat vehicleMixedCapRate (f.vehicleExpensesBani : Rat)
          let dRonInt := ratMin (f.ronNonBankInterestBani : Rat) (f.ronNonBankBnrCapBani : Rat)
          let totDed := otherDed + dSchol + dProto + dSocial + dProfOrg + dVeh + dRonInt
          .value {
            art68_6BaseBani := base6
            deductibleScholarshipsBani := dSchol
            deductibleProtocolBani := dProto
            deductibleSocialBani := dSocial
            deductibleEurCappedTotalBani := 0
            deductibleMandatoryProfOrgBani := dProfOrg
            deductibleVehicleBani := dVeh
            deductibleRonInterestBani := dRonInt
            totalDeductibleBani := totDed
            netIncomeBani := gross - totDed
          }
    | some r =>
        let gross : Rat := (f.grossIncomeBani : Rat)
        let otherDed : Rat := (f.fullyDeductibleOtherExpensesBani : Rat)
        let base6 : Rat := ratNonneg (gross - otherDed)
        let dSchol := ratMin (f.privateScholarshipsBani : Rat) (applyRateRat scholarshipCapRate base6)
        let dProto := ratMin (f.protocolExpensesBani : Rat) (applyRateRat protocolCapRate base6)
        let dSocial := ratMin (f.socialExpensesBani : Rat) (applyRateRat socialExpenseCapRate (f.staffSalariesBani : Rat))
        let cap400 := eurWholeToBaniRat 400 r
        let cap100 := eurWholeToBaniRat 100 r
        let cap4000 := eurWholeToBaniRat 4000 r
        let dEur :=
          ratMin (f.voluntaryPensionBani : Rat) cap400 +
          ratMin (f.occupationalPensionBani : Rat) cap400 +
          ratMin (f.peppContributionBani : Rat) cap400 +
          ratMin (f.voluntaryHealthBani : Rat) cap400 +
          ratMin (f.profAssocDuesBani : Rat) cap4000 +
          ratMin (f.gymSubscriptionBani : Rat) cap100 +
          ratMin (f.personalEtfAcqBani : Rat) cap400
        let dProfOrg := ratMin (f.mandatoryProfOrgBani : Rat) (applyRateRat profOrgCapRate gross)
        let dVeh := if f.vehicleExclusiveOrExempt then (f.vehicleExpensesBani : Rat)
                    else applyRateRat vehicleMixedCapRate (f.vehicleExpensesBani : Rat)
        let dRonInt := ratMin (f.ronNonBankInterestBani : Rat) (f.ronNonBankBnrCapBani : Rat)
        let totDed := otherDed + dSchol + dProto + dSocial + dEur + dProfOrg + dVeh + dRonInt
        .value {
          art68_6BaseBani := base6
          deductibleScholarshipsBani := dSchol
          deductibleProtocolBani := dProto
          deductibleSocialBani := dSocial
          deductibleEurCappedTotalBani := dEur
          deductibleMandatoryProfOrgBani := dProfOrg
          deductibleVehicleBani := dVeh
          deductibleRonInterestBani := dRonInt
          totalDeductibleBani := totDed
          netIncomeBani := gross - totDed
        }

/-- Input facts for `Art. 68^1` sports activity contract final withholding. -/
structure Art68_1SportsFacts where
  grossPaymentBani : Nat
  cassWithheldAtSourceBani : Nat
  payerHasBookkeepingObligation : Bool
  payeeIsAssociationOrBookkeepingEntity : Bool
deriving DecidableEq, Repr

/-- Output of `Art. 68^1` sports activity contract withholding calculation. -/
structure Art68_1SportsResult where
  withholdingApplies : Bool
  taxableBaseBani : Rat
  finalPitWithheldBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Art. 68^1(1)-(6)`: Final 10% withholding tax on sports contracts applied to
    `gross - CASS withheld at source` (`Art. 68^1(3)`), remitted by day 25 of next month (`Art. 68^1(4)`),
    exempt from withholding when paid to associations/bookkeeping entities (`Art. 68^1(5)`). -/
def evalArt68_1Sports (f : Art68_1SportsFacts) : Art68_1SportsResult :=
  if !f.payerHasBookkeepingObligation || f.payeeIsAssociationOrBookkeepingEntity then
    { withholdingApplies := false
      taxableBaseBani := 0
      finalPitWithheldBani := 0
      remittanceDayOfNextMonth := 0 }
  else
    let base : Rat := ratNonneg ((f.grossPaymentBani : Rat) - (f.cassWithheldAtSourceBani : Rat))
    { withholdingApplies := true
      taxableBaseBani := base
      finalPitWithheldBani := applyRateRat pitStandardRate base
      remittanceDayOfNextMonth := 25 }

/-- Input facts for `Art. 68^2` ANRP compensation proceeds. -/
structure Art68_2AnrpFacts where
  grossPaymentBani : Nat
  isOriginalOwnerOrHeir : Bool
  art7CriteriaMetCount : Nat
  annualRealSystemPitDueBani : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 68^2` ANRP compensation advance withholding & annual credit. -/
structure Art68_2AnrpResult where
  qualifiedAsIndependentActivity : Bool
  advanceWithheldByCecBankBani : Rat
  annualSettlementDiffBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Art. 68^2(1)-(5)`: Non-owner/non-heir acquirers meeting at least 4 of `Art. 7 pct. 3` criteria
    suffer 10% advance withholding by CEC Bank S.A. on gross, credited in annual D212 (`Art. 123(8)`). -/
def evalArt68_2Anrp (f : Art68_2AnrpFacts) : Art68_2AnrpResult :=
  let qualified := !f.isOriginalOwnerOrHeir && decide (4 ≤ f.art7CriteriaMetCount)
  if !qualified then
    { qualifiedAsIndependentActivity := false
      advanceWithheldByCecBankBani := 0
      annualSettlementDiffBani := 0
      remittanceDayOfNextMonth := 0 }
  else
    let adv := applyRateRat pitStandardRate (f.grossPaymentBani : Rat)
    { qualifiedAsIndependentActivity := true
      advanceWithheldByCecBankBani := adv
      annualSettlementDiffBani := (f.annualRealSystemPitDueBani : Rat) - adv
      remittanceDayOfNextMonth := 25 }

/-- Input facts for `Art. 68^3` short-term accommodation services (tourism economic operator). -/
structure Art68_3AccommFacts where
  grossReceiptsBani : Nat
  platformCommissionRetainedBani : Nat   -- Excluded from gross per Art. 68^3(3)
deriving DecidableEq, Repr

/-- Output of `Art. 68^3` short-term accommodation services tax calculation. -/
structure Art68_3AccommResult where
  statutoryGrossBani : Rat
  flatDeduction30Bani : Rat
  netAnnualIncomeBani : Rat
  finalAnnualPitBani : Rat
deriving DecidableEq, Repr

/-- `Art. 68^3(1)-(12)`: Gross excludes platform commissions (`Art. 68^3(3)`), 30% flat expense
    deduction (`Art. 68^3(2)`), 10% final PIT via D212 by May 25 (`Art. 68^3(6), (9), (10)`). -/
def evalArt68_3Accommodation (f : Art68_3AccommFacts) : Art68_3AccommResult :=
  let gross := ratNonneg ((f.grossReceiptsBani : Rat) - (f.platformCommissionRetainedBani : Rat))
  let ded := applyRateRat shortTermAccommDedRate gross
  let net := gross - ded
  { statutoryGrossBani := gross
    flatDeduction30Bani := ded
    netAnnualIncomeBani := net
    finalAnnualPitBani := applyRateRat pitStandardRate net }

/-- Input facts for `Art. 69` & `Art. 69^1` income-norm eligibility and 2-year lock-in. -/
structure Art69EligibilityFacts where
  isLiberalProfession : Bool                -- Art. 69(1): excluded from norm
  inNomenclatorCaen : Bool                  -- Art. 69(2)
  hasMixedNonNormActivity : Bool            -- Art. 69(7): forces real system for all
  priorYearGrossBani : Nat                  -- Art. 69(9): > EUR 25,000 forces real system next year
  priorYearBnrAnnualAvg : Option BnrRate    -- Art. 69(9): BNR annual average EUR/RON rate
  optedRealSystemYear : Option Nat          -- Art. 69^1(2)-(3): 2-year consecutive lock-in
  evalYear : Nat
  filedReturnToNormRequest : Bool           -- Art. 69^1(2): must explicitly opt back after 2 years
deriving Repr

/-- Regime determination under `Arts. 69` & `69^1`. -/
inductive IndependentRegime where
  | incomeNorm
  | mandatoryRealSystem
  | optedRealSystemLocked
deriving DecidableEq, Repr

/-- `Arts. 69(1), (7), (9)` & `69^1(1)-(3)`: Determine whether taxpayer uses income norms or real system.
    Short-circuits mandatory disqualifiers (liberal profession, non-nomenclator, mixed activity, active
    2-year opt-in lock-in) before requesting the prior-year BNR annual average rate for the EUR 25,000 test! -/
def evalArt69NormEligibility (f : Art69EligibilityFacts) : Verdict IndependentRegime :=
  if f.isLiberalProfession || !f.inNomenclatorCaen || f.hasMixedNonNormActivity then
    .value .mandatoryRealSystem
  else
    let lockActive : Bool :=
      match f.optedRealSystemYear with
      | none => false
      | some y0 =>
          if f.evalYear < y0 then false
          else if f.evalYear ≤ y0 + 1 then true
          else !f.filedReturnToNormRequest
    if lockActive then .value .optedRealSystemLocked
    else if f.priorYearGrossBani == 0 then .value .incomeNorm
    else match f.priorYearBnrAnnualAvg with
      | none => .blocked (.missing [.bnrFixingCloseFY])
      | some avgRate =>
          let thresh25k := eurWholeToBaniRat 25000 avgRate
          if thresh25k < (f.priorYearGrossBani : Rat) then .value .mandatoryRealSystem
          else .value .incomeNorm

/-- Input facts for `Art. 69(3)-(6), (10)` & `Art. 69^2` norm-based annual PIT calculation. -/
structure Art69NormTaxFacts where
  publishedNormsBani : List Nat       -- Published norm(s) for each activity (Art. 69(6))
  jan1MinWageBani : Nat               -- Art. 69(3): floor = 12 * Jan 1 MW per activity
  activeDaysInYear : Nat              -- Art. 69(5): pro-rata for fractional calendar year
  totalDaysInYear : Nat
  correctionFactorNum : Nat           -- Art. 69(10): e.g. 80/100 for 20% reduction, 100/100 = unadjusted
  correctionFactorDen : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 69` / `Art. 69^2` income-norm PIT computation. -/
structure Art69NormTaxResult where
  flooredSumNormBani : Rat
  adjustedNormBani : Rat
  annualPitBani : Rat
deriving DecidableEq, Repr

/-- `Art. 69(3), (5), (6), (10)` & `Art. 69^2(1)-(2)`: Enforce `12 * Jan 1 MW` minimum floor per activity,
    sum across norm activities, apply fractional-year proration and correction factor, and tax at 10%. -/
def evalArt69NormTax (f : Art69NormTaxFacts) : Verdict Art69NormTaxResult :=
  if f.totalDaysInYear == 0 || f.correctionFactorDen == 0 || f.totalDaysInYear < f.activeDaysInYear then
    .blocked (.conflict conflictIdArt69ZeroYearDays 6905)
  else
    let floor12 : Nat := 12 * f.jan1MinWageBani
    let flooredSum : Nat :=
      f.publishedNormsBani.foldl (fun acc n => acc + (if n < floor12 then floor12 else n)) 0
    let prorated : Rat :=
      ((flooredSum : Rat) * (f.activeDaysInYear : Rat)) / (f.totalDaysInYear : Rat)
    let adjusted : Rat :=
      (prorated * (f.correctionFactorNum : Rat)) / (f.correctionFactorDen : Rat)
    .value {
      flooredSumNormBani := (flooredSum : Rat)
      adjustedNormBani := adjusted
      annualPitBani := applyRateRat pitStandardRate adjusted
    }

/-!
## 5. Intellectual Property & Rental Income (`Arts. 72, 72^1, 73, 84, 84^1, 85`)
-/

/-- Special IP category carve-out under `Art. 72(3)` and `Art. 72^1(2)`. -/
inductive IpCategory where
  | standardCreator     -- 40% flat deduction
  | heirsExploitation   -- NO 40% flat deduction; deduct OGC/payer fees only
  | resaleRight         -- Drept de suită: NO 40% flat deduction
  | privateCopyComp     -- Remunerație compensatorie copie privată: NO 40% flat deduction
deriving DecidableEq, Repr

/-- Input facts for `Arts. 72, 72^1, 73` IP income taxation. -/
structure IpIncomeFacts where
  grossBani : Nat
  category : IpCategory
  ogcFeesBani : Nat                            -- Used for heirs/resaleRight/privateCopyComp
  payerHasBookkeepingObligation : Bool         -- Art. 72(2) vs Art. 72^1
  payeeIsAssociationOrBookkeepingEntity : Bool -- Art. 72(6) withholding exemption
  optedRealSystemArt73 : Bool                  -- Art. 73: 2-year real-system option
deriving DecidableEq, Repr

/-- Output of `Arts. 72, 72^1, 73` IP tax evaluation. -/
structure IpIncomeResult where
  usesRealSystemArt68 : Bool
  finalWithholdingByPayer : Bool
  flatDeductionBani : Rat
  netIncomeBani : Rat
  pitDueBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Arts. 72, 72^1, 73`: Compute IP net income and 10% PIT (40% flat deduction -> 60% net for standard
    creators; OGC-only deduction for heirs/resale/private-copy; withholding vs D212 vs Art. 73 real system). -/
def evalIpIncome (f : IpIncomeFacts) : IpIncomeResult :=
  if f.optedRealSystemArt73 then
    { usesRealSystemArt68 := true
      finalWithholdingByPayer := false
      flatDeductionBani := 0
      netIncomeBani := 0
      pitDueBani := 0
      remittanceDayOfNextMonth := 0 }
  else
    let gross : Rat := (f.grossBani : Rat)
    let (ded, net) :=
      match f.category with
      | .standardCreator =>
          let d := applyRateRat ipFlatDedRate gross
          (d, gross - d)
      | .heirsExploitation | .resaleRight | .privateCopyComp =>
          let d : Rat := (f.ogcFeesBani : Rat)
          (d, ratNonneg (gross - d))
    let withheld := f.payerHasBookkeepingObligation && !f.payeeIsAssociationOrBookkeepingEntity
    { usesRealSystemArt68 := false
      finalWithholdingByPayer := withheld
      flatDeductionBani := ded
      netIncomeBani := net
      pitDueBani := applyRateRat pitStandardRate net
      remittanceDayOfNextMonth := if withheld then 25 else 0 }

/-- Rental channel classification across `Arts. 84, 84^1, 85`. -/
inductive RentalChannel where
  | individualTenantArt84                   -- D212 by landlord, 20% flat deduction
  | agriculturalLeaseArendaArt84            -- Final withholding by payer, 20% flat deduction
  | legalPersonPayerCashArt84_1             -- Final withholding by legal person, 20% flat deduction
  | legalPersonPayerInKindOrDepositArt84_1_8 -- Exception Art. 84^1(8): D212 by landlord, 20% flat deduction
deriving DecidableEq, Repr

/-- Input facts for `Arts. 84 & 84^1` rental / agricultural lease taxation. -/
structure RentalFacts where
  channel : RentalChannel
  contractualRentBani : Nat
  landlordExpensesPaidByTenantBani : Nat   -- Added to gross per Art. 84(1) & Art. 84^1(1)
deriving DecidableEq, Repr

/-- Output of `Arts. 84 & 84^1` rental taxation. -/
structure RentalResult where
  grossBani : Rat
  flatDeduction20Bani : Rat
  netIncomeBani : Rat
  pitDueBani : Rat
  withheldFinalByPayer : Bool
  requiresD212ByLandlord : Bool
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Arts. 84 & 84^1`: Compute 20% flat expense deduction (`net = 80% * gross`) and 10% PIT,
    distinguishing final withholding (`arendă` and `Art. 84^1` cash) from D212 self-assessment
    (`Art. 84` individual tenants and `Art. 84^1(8)` exclusively-in-kind / deposit-applied rent). -/
def evalArt84Rental (f : RentalFacts) : RentalResult :=
  let gross : Rat := (f.contractualRentBani : Rat) + (f.landlordExpensesPaidByTenantBani : Rat)
  let ded := applyRateRat rentalFlatDedRate gross
  let net := gross - ded
  let withheld :=
    match f.channel with
    | .agriculturalLeaseArendaArt84 | .legalPersonPayerCashArt84_1 => true
    | .individualTenantArt84 | .legalPersonPayerInKindOrDepositArt84_1_8 => false
  { grossBani := gross
    flatDeduction20Bani := ded
    netIncomeBani := net
    pitDueBani := applyRateRat pitStandardRate net
    withheldFinalByPayer := withheld
    requiresD212ByLandlord := !withheld
    remittanceDayOfNextMonth := if withheld then 25 else 0 }

/-- Input facts for `Art. 85` personal short-term room rental (1 to 7 rooms inclusive). -/
structure Art85ShortTermFacts where
  roomsCount : Nat
  grossReceiptsBani : Nat
  platformCommissionRetainedBani : Nat   -- Excluded from gross per Art. 85(3)
deriving DecidableEq, Repr

/-- `Art. 85(1)-(11)`: Short-term rental of 1–7 rooms in personal residences -> 30% flat deduction,
    10% final PIT via D212 by May 25. Zero rooms is a conflict; `> 7` rooms falls outside `Art. 85` (`Art. 68^3`). -/
def evalArt85ShortTermRooms (f : Art85ShortTermFacts) : Verdict Art68_3AccommResult :=
  if f.roomsCount == 0 then
    .blocked (.conflict conflictIdArt85ZeroRooms 8501)
  else if 7 < f.roomsCount then
    .blocked (.outOfScope outOfScopeIdArt85Over7Rooms)
  else
    let gross := ratNonneg ((f.grossReceiptsBani : Rat) - (f.platformCommissionRetainedBani : Rat))
    let ded := applyRateRat shortTermAccommDedRate gross
    let net := gross - ded
    .value {
      statutoryGrossBani := gross
      flatDeduction30Bani := ded
      netAnnualIncomeBani := net
      finalAnnualPitBani := applyRateRat pitStandardRate net
    }

/-!
## 6. Annual Loss Carry-Forward, Bonification, D212, 3.5% Redirection & Co-Ownership
    (`Arts. 118, 121, 122, 123, 123^1, 124, 125`)
-/

/-- A carried-forward prior fiscal loss from the same income source (and same country for foreign income). -/
structure PriorLossItem where
  originYear : Nat
  remainingBani : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 118(4)-(5), (7)` 70%-capped 5-year loss carry-forward offset. -/
structure Art118LossResult where
  eligibleLossPoolBani : Rat
  annualCap70Bani : Rat
  lossOffsetUsedBani : Rat
  recalculatedNetBani : Rat
  expiredDefinitiveLossBani : Rat
deriving DecidableEq, Repr

/-- `Art. 118(4), (5), (7)`: Offset carried-forward prior losses within the 5-year window
    (`originYear < currentYear ≤ originYear + 5`), strictly capped at `70%` of positive current net income. -/
def evalArt118LossCarryforward (currentYear : Nat) (currentNetBani : Int)
    (priorLosses : List PriorLossItem) : Art118LossResult :=
  let eligibleNat : Nat :=
    priorLosses.foldl (fun acc item =>
      if item.originYear < currentYear && currentYear ≤ item.originYear + 5 then
        acc + item.remainingBani
      else acc) 0
  let expiredNat : Nat :=
    priorLosses.foldl (fun acc item =>
      if item.originYear + 5 < currentYear then acc + item.remainingBani else acc) 0
  let posNet : Rat := ratNonneg (currentNetBani : Rat)
  let cap70 : Rat := applyRateRat lossCarryforwardCapRate posNet
  let eligible : Rat := (eligibleNat : Rat)
  let used : Rat := ratMin eligible cap70
  { eligibleLossPoolBani := eligible
    annualCap70Bani := cap70
    lossOffsetUsedBani := used
    recalculatedNetBani := if currentNetBani ≤ 0 then (currentNetBani : Rat) else posNet - used
    expiredDefinitiveLossBani := (expiredNat : Rat) }

/-- `Art. 118(2)-(2^4)`: Deduct proportional CAS and CASS (excluding `Art. 174(6)` top-up difference)
    from recalculated net income, capped at recalculated net so taxable base is always `≥ 0`. -/
def art118TaxableBaseAfterSsc (recalculatedNetBani : Rat) (deductibleCasBani : Rat)
    (deductibleCassArt174_1Bani : Rat) : Rat :=
  let netPos := ratNonneg recalculatedNetBani
  let sscTotal := ratNonneg deductibleCasBani + ratNonneg deductibleCassArt174_1Bani
  let cappedSsc := ratMin netPos sscTotal
  netPos - cappedSsc

/-- Input facts for `Art. 121` (and `Art. 151(14)`, `Art. 174(17)`) early-payment bonification gate. -/
structure BonificationFacts where
  liabilityBani : Nat
  enactedBudgetRatePct : Option Nat   -- Percentage 0..10 set by annual State Budget Law
  paidWithinBudgetDeadline : Bool
  meetsBudgetLawConditions : Bool
deriving DecidableEq, Repr

/-- Output of `Art. 121` / `Art. 151(14)` / `Art. 174(17)` early-payment bonification gate. -/
structure BonificationResult where
  bonificationBani : Rat
  netPayableBani : Rat
deriving DecidableEq, Repr

/-- `Art. 121(1)-(2)` (and `Art. 151(14)`, `Art. 174(17)`): Up to 10% early-payment bonification
    strictly gated on an annual State Budget Law enactment and timely compliance. -/
def evalArt121Bonification (f : BonificationFacts) : Verdict BonificationResult :=
  match f.enactedBudgetRatePct with
  | none =>
      .value { bonificationBani := 0, netPayableBani := (f.liabilityBani : Rat) }
  | some pct =>
      if 10 < pct then
        .blocked (.conflict conflictIdArt121RateOver10Pct 12101)
      else if !f.paidWithinBudgetDeadline || !f.meetsBudgetLawConditions then
        .value { bonificationBani := 0, netPayableBani := (f.liabilityBani : Rat) }
      else
        let bon : Rat := ((f.liabilityBani : Rat) * (pct : Rat)) / 100
        .value { bonificationBani := bon, netPayableBani := (f.liabilityBani : Rat) - bon }

/-- `Art. 122(3)`: Statutory D212 filing & payment deadline: 25 May inclusive of `incomeYear + 1`. -/
def d212DeadlineDay (incomeYear : Nat) : Day :=
  ymd ((incomeYear + 1 : Nat) : Int) 5 25

/-- `Art. 122(5)`: Pro-rata reduction of annual net/taxable income for severe/accentuated disability
    exempt calendar days under `Art. 60 pct. 1`. -/
def evalArt122DisabilityReduction (annualNetBani : Nat) (exemptDays totalYearDays : Nat) :
    Verdict Rat :=
  if totalYearDays == 0 || totalYearDays < exemptDays then
    .blocked (.conflict conflictIdArt122InvalidDays 12205)
  else
    let taxableDays : Nat := totalYearDays - exemptDays
    .value (((annualNetBani : Rat) * (taxableDays : Rat)) / (totalYearDays : Rat))

/-- Input facts for `Art. 123(1), (1^2), (2), (7), (8)` annual D212 tax settlement. -/
structure Art123SettlementFacts where
  art118TaxableBaseBani : Nat       -- Taxed at 10% (Art. 123(1))
  art119NetCapGainBani : Nat        -- Taxed at 16% (Art. 123(1^2))
  nonWithheldRentAndIpNetBani : Nat -- Taxed at 10% (Art. 123(2))
  advanceWithheldArt68_2Bani : Nat  -- Credited per Art. 123(8)
deriving DecidableEq, Repr

/-- Output of `Art. 123` annual D212 tax settlement. -/
structure Art123SettlementResult where
  grossAnnualPitBani : Rat
  netSettlementBani : Rat           -- Positive = payable, negative = refundable under CPF
deriving DecidableEq, Repr

/-- `Art. 123(1), (1^2), (2), (8)`: Compute annual D212 PIT across `Art. 118` (10%), `Art. 119` (16%),
    and non-withheld rental/IP (`Art. 123(2)`, 10%), crediting `Art. 68^2` advance payments. -/
def evalArt123Settlement (f : Art123SettlementFacts) : Art123SettlementResult :=
  let grossPit :=
    applyRateRat pitStandardRate (f.art118TaxableBaseBani : Rat) +
    applyRateRat capGainAnnualRate (f.art119NetCapGainBani : Rat) +
    applyRateRat pitStandardRate (f.nonWithheldRentAndIpNetBani : Rat)
  { grossAnnualPitBani := grossPit
    netSettlementBani := grossPit - (f.advanceWithheldArt68_2Bani : Rat) }

/-- Input facts for `Art. 123^1` 3.5% NGO / cult / private-scholarship tax redirection. -/
structure Art123_1RedirectionFacts where
  isSalaryOrAssimilatedArt78_82 : Bool     -- Art. 123^1(1): restricted to Art. 78(6) & Art. 82(6)
  annualSalaryPitBani : Nat
  requestedRatePerMille : Nat              -- 0..35 representing 0.0%..3.5%
  durationYears : Nat                      -- 1 or 2 consecutive years max (Art. 123^1(3), (7))
  beneficiaryInAnafRegistry : Bool         -- Art. 123^1(2), (9), (10): mandatory Art. 25(4^1) Registry check
  alreadyRedirectedSamePeriodSource : Bool -- Art. 123^1(8): single redirection per period & source
  filingDay : Day
  incomeYear : Nat
  viaEmployerWithholdingOption : Bool      -- Art. 123^1(6): employer option vs ANAF D230
deriving DecidableEq, Repr

/-- Output of `Art. 123^1` 3.5% redirection evaluation. -/
structure Art123_1RedirectionResult where
  permitted : Bool
  redirectedAmountBani : Rat
  mustRefuseUnregistered : Bool
  forfeitedLateFiling : Bool
deriving DecidableEq, Repr

/-- `Art. 123^1(1)-(10)`: Evaluate up to 3.5% NGO / cult / scholarship redirection.
    Enforces: Art. 78(6)/82(6) salary scope, `≤ 3.5%` rate cap, `1–2` year max duration,
    no duplicate redirection, mandatory ANAF `Art. 25(4^1)` Registry verification, and 25 May deadline. -/
def evalArt123_1Redirection (f : Art123_1RedirectionFacts) : Verdict Art123_1RedirectionResult :=
  if 35 < f.requestedRatePerMille then
    .blocked (.conflict conflictIdArt123_1RateOver35 12301)
  else if f.durationYears == 0 || 2 < f.durationYears then
    .blocked (.conflict conflictIdArt123_1DurationInvalid 12301)
  else if f.alreadyRedirectedSamePeriodSource then
    .blocked (.conflict conflictIdArt123_1DuplicateSource 12301)
  else if !f.isSalaryOrAssimilatedArt78_82 then
    .value { permitted := false, redirectedAmountBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := false }
  else if !f.beneficiaryInAnafRegistry then
    .value { permitted := false, redirectedAmountBani := 0, mustRefuseUnregistered := true, forfeitedLateFiling := false }
  else if !f.viaEmployerWithholdingOption && d212DeadlineDay f.incomeYear < f.filingDay then
    .value { permitted := false, redirectedAmountBani := 0, mustRefuseUnregistered := false, forfeitedLateFiling := true }
  else
    let amt : Rat := ((f.annualSalaryPitBani : Rat) * (f.requestedRatePerMille : Rat)) / 1000
    .value { permitted := true, redirectedAmountBani := amt, mustRefuseUnregistered := false, forfeitedLateFiling := false }

/-- `Art. 124`: Co-owned asset/right net income allocation (pro-rata by known share, or equal split `1/n`). -/
def evalArt124CoOwnerShare (totalNetBani : Rat) (knownShare : Option (Nat × Nat))
    (coOwnerCount : Nat) : Verdict Rat :=
  match knownShare with
  | some (num, den) =>
      if den == 0 || den < num then
        .blocked (.conflict conflictIdArt124ZeroOwnersOrDen 12400)
      else
        .value ((totalNetBani * (num : Rat)) / (den : Rat))
  | none =>
      if coOwnerCount == 0 then
        .blocked (.conflict conflictIdArt124ZeroOwnersOrDen 12400)
      else
        .value (totalNetBani / (coOwnerCount : Rat))

/-- Partner type in an `Art. 125` association without legal personality. -/
inductive AssocPartnerType where
  | individualsOnlyRealSystem         -- Art. 125(4)-(6): pro-rata distribution, Feb end deadline
  | withCitLegalPersonTitleII         -- Art. 125(8): final Title II tax by PJ, no Title IV obligations
  | withMicroLegalPersonTitleIII      -- Art. 125(9): final Title III tax by PJ, no Title IV obligations
  | normOrFlatIndividualsArt125_10    -- Art. 125(10): not distributed; individual norm/flat rules apply
deriving DecidableEq, Repr

/-- Output of `Art. 125` association without legal personality evaluation. -/
structure Art125AssocResult where
  allocatedNetOrLossBani : Rat
  taxWithheldFinalByLegalPerson : Bool
  individualHasTitleIVObligations : Bool
  lossesCarryForwardInTitleIV : Bool
  annualDistributionDeadline : Day
deriving DecidableEq, Repr

/-- `Art. 125(4)-(10)`: Evaluate net/loss distribution and regime for associations without legal personality.
    Annual distribution declaration is due last day of February of `incomeYear + 1` (`Art. 125(4)`). -/
def evalArt125Association (incomeYear : Nat) (partnerType : AssocPartnerType)
    (assocNetBani : Rat) (shareNum shareDen : Nat) : Verdict Art125AssocResult :=
  if shareDen == 0 || shareDen < shareNum then
    .blocked (.conflict conflictIdArt124ZeroOwnersOrDen 12505)
  else
    let nextYear : Int := ((incomeYear + 1 : Nat) : Int)
    let febEnd : Day := ymd nextYear 2 (daysInMonth nextYear 2)
    let alloc : Rat := (assocNetBani * (shareNum : Rat)) / (shareDen : Rat)
    match partnerType with
    | .individualsOnlyRealSystem =>
        .value {
          allocatedNetOrLossBani := alloc
          taxWithheldFinalByLegalPerson := false
          individualHasTitleIVObligations := true
          lossesCarryForwardInTitleIV := true
          annualDistributionDeadline := febEnd
        }
    | .withCitLegalPersonTitleII | .withMicroLegalPersonTitleIII =>
        .value {
          allocatedNetOrLossBani := alloc
          taxWithheldFinalByLegalPerson := true
          individualHasTitleIVObligations := false
          lossesCarryForwardInTitleIV := false
          annualDistributionDeadline := febEnd
        }
    | .normOrFlatIndividualsArt125_10 =>
        .value {
          allocatedNetOrLossBani := 0
          taxWithheldFinalByLegalPerson := false
          individualHasTitleIVObligations := true
          lossesCarryForwardInTitleIV := false
          annualDistributionDeadline := febEnd
        }

/-!
## 7. Non-Residents & Foreign-Source Income (`Arts. 126, 128, 129, 130, 131`)
-/

/-- `Art. 126(1)-(2)`: Non-resident PFA operating via a Romanian permanent establishment is taxed
    at 10% on PE-attributable net income (`PE gross - PE deductible expenses`). -/
def evalArt126NonResidentPePfa (peGrossBani peDeductibleBani : Nat) : Rat × Rat :=
  let net : Rat := (peGrossBani : Rat) - (peDeductibleBani : Rat)
  (net, art64StandardPit net)

/-- Input facts for `Art. 128` EU/EEA non-resident eligibility for Romanian resident deductions. -/
structure Art128EuEeaFacts where
  isEuMemberResident : Bool
  isEeaNonEuResident : Bool
  hasRoInfoExchangeInstrument : Bool  -- Required for non-EU EEA states (Art. 128(3))
  hasJustifyingDocuments : Bool       -- Art. 128(2)
  alreadyDeductedInHomeState : Bool   -- Art. 128(2): must NOT be deducted in state of residence
deriving DecidableEq, Repr

/-- `Art. 128(1)-(3)`: Determine whether an EU/EEA non-resident is entitled to Romanian resident deductions. -/
def evalArt128EuEeaDeductionEligibility (f : Art128EuEeaFacts) : Bool :=
  let stateEligible :=
    f.isEuMemberResident || (f.isEeaNonEuResident && f.hasRoInfoExchangeInstrument)
  stateEligible && f.hasJustifyingDocuments && !f.alreadyDeductedInHomeState

/-- `Art. 129(1)-(3)`: Other non-resident RO-source income (outside `Arts. 126, 127` and Title VI):
    taxed per source at category rate (10% default), final tax; self-declared unless withheld at source. -/
structure Art129OtherNonResResult where
  finalPitBani : Rat
  mustSelfDeclareAndPay : Bool
deriving DecidableEq, Repr

def evalArt129OtherNonResident (taxableBaseBani : Nat) (withheldAtSource : Bool) :
    Art129OtherNonResResult :=
  { finalPitBani := applyRateRat pitStandardRate (taxableBaseBani : Rat)
    mustSelfDeclareAndPay := !withheldAtSource }

/-- `Art. 130(2^1)-(2^2)`: Foreign pension PIT = 10% on
    `max(0, annualGross - 12 * monthlyExemptArt100 - annualCassDue)`. -/
def evalArt130ForeignPensionPit (annualGrossBani monthlyExemptArt100Bani annualCassBani : Nat) :
    Rat :=
  let annualExempt : Rat := (12 * monthlyExemptArt100Bani : Rat)
  let base : Rat := ratNonneg ((annualGrossBani : Rat) - annualExempt - (annualCassBani : Rat))
  applyRateRat pitStandardRate base

/-- Bilateral DTT double-taxation relief method under `Art. 131(1)-(2)`. -/
inductive DttReliefMethod where
  | creditMethod
  | exemptionMethod
  | noDttInForce
deriving DecidableEq, Repr

/-- Input facts for `Art. 131` per-country & per-nature foreign tax credit / exemption calculation. -/
structure Art131ForeignReliefFacts where
  method : DttReliefMethod
  incomeInArt61Category : Bool           -- Art. 131(3)(c)
  hasProofForeignTaxPaid : Bool          -- Art. 131(3)(b)
  foreignIncomeTaxableRoBani : Nat       -- Foreign taxable base converted to RON at BNR annual avg
  roTaxRateOnCategory : Rate             -- e.g. 10% (Art. 64) or 16% (dividends / Art. 119)
  foreignTaxPaidRonBani : Option Nat     -- Converted at BNR annual avg (Art. 131(6)); none if missing FX

/-- Output of `Art. 131` foreign tax relief computation. -/
structure Art131ForeignReliefResult where
  roTaxBeforeReliefBani : Rat
  foreignTaxCreditAllowedBani : Rat
  netRoTaxPayableBani : Rat
  mustDeclareInD212 : Bool
deriving DecidableEq, Repr

/-- `Art. 131(1)-(6)`: Compute individual foreign tax credit (strictly capped at the Romanian tax
    attributable to the foreign income, per country and per income nature) or DTT exemption. -/
def evalArt131ForeignRelief (f : Art131ForeignReliefFacts) : Verdict Art131ForeignReliefResult :=
  let roTax := applyRateRat f.roTaxRateOnCategory (f.foreignIncomeTaxableRoBani : Rat)
  match f.method with
  | .noDttInForce =>
      .value {
        roTaxBeforeReliefBani := roTax
        foreignTaxCreditAllowedBani := 0
        netRoTaxPayableBani := roTax
        mustDeclareInD212 := true
      }
  | .exemptionMethod =>
      if f.incomeInArt61Category then
        .value {
          roTaxBeforeReliefBani := roTax
          foreignTaxCreditAllowedBani := roTax
          netRoTaxPayableBani := 0
          mustDeclareInD212 := true
        }
      else
        .value {
          roTaxBeforeReliefBani := roTax
          foreignTaxCreditAllowedBani := 0
          netRoTaxPayableBani := roTax
          mustDeclareInD212 := true
        }
  | .creditMethod =>
      if !f.incomeInArt61Category || !f.hasProofForeignTaxPaid then
        .value {
          roTaxBeforeReliefBani := roTax
          foreignTaxCreditAllowedBani := 0
          netRoTaxPayableBani := roTax
          mustDeclareInD212 := true
        }
      else match f.foreignTaxPaidRonBani with
        | none => .blocked (.missing [.bnrFixingCloseFY])
        | some paidRon =>
            let credit := ratMin (paidRon : Rat) roTax
            .value {
              roTaxBeforeReliefBani := roTax
              foreignTaxCreditAllowedBani := credit
              netRoTaxPayableBani := roTax - credit
              mustDeclareInD212 := true
            }

/-!
## 8. Title V Social Contributions Residual
    (`Arts. 136, 137, 150, 151, 153, 174, 174^1, 180, 182^1, 216, 218, 220^8`)
-/

/-- Input facts for `Arts. 136, 137, 150` CAS payer status & exemption check. -/
structure CasPayerFacts where
  isDigitalNomadUnder183Days : Bool      -- Art. 136(b): excluded from CAS
  isProsumerUnder27kWNonOug44 : Bool     -- Art. 137(1)(b): excluded from CAS
  isArt72_3IpSpecialCategory : Bool      -- Art. 137(1)(b^1): heirs/resale/private-copy excluded
  isOwnPensionSystemOrPensioner : Bool   -- Art. 150(1): exempt on independent & IP income
  isSalariedIndividual : Bool            -- Art. 150(2): exempt from CAS on IP income only
  incomeIsIpOnly : Bool
  isArt60PitExempt : Bool                -- Art. 137(2): PIT exemption does NOT waive CAS!
deriving DecidableEq, Repr

/-- `Arts. 136, 137, 150`: Determine whether an individual owes CAS on independent/IP income. -/
def isCasObligated (f : CasPayerFacts) : Bool :=
  if f.isDigitalNomadUnder183Days then false
  else if f.isProsumerUnder27kWNonOug44 then false
  else if f.incomeIsIpOnly && f.isArt72_3IpSpecialCategory then false
  else if f.isOwnPensionSystemOrPensioner then false
  else if f.incomeIsIpOnly && f.isSalariedIndividual then false
  else true

/-- Input facts for `Art. 151(1), (3), (4), (9), (10)` self-employed & IP/sports CAS settlement. -/
structure Art151CasFacts where
  casObligated : Bool
  jan1MinWageBani : Nat
  cumulatedRealizedIncomeBani : Nat
  chosenBaseBani : Nat
  midYearExemptionMonths : Option Nat    -- Art. 151(3): months from Jan 1 until becoming Art. 150 exempt (0..11)
  casWithheldByPayersBani : Nat          -- Art. 151(6)-(9): withheld by sports/IP payer
  casPaidVoluntarilyBani : Nat           -- Art. 151(4): non-refundable even if below 12 MW!
deriving DecidableEq, Repr

/-- Output of `Art. 151` CAS computation. -/
structure Art151CasResult where
  applicableMinFloorBani : Nat
  effectiveBaseBani : Rat
  annualCasDueBani : Rat
  additionalD212PayableBani : Rat
  priorPaymentsNonRefundable : Bool
deriving DecidableEq, Repr

/-- `Art. 151(1)-(10)`: Compute self-employed / IP / sports annual CAS, including `Art. 151(3)`
    mid-year exemption proration (`months * Jan 1 MW`), `12 MW / 24 MW` thresholds, `Art. 151(9)`
    withholding credit, and `Art. 151(4)` non-refundability of voluntary/sub-12-MW payments. -/
def evalArt151Cas (f : Art151CasFacts) : Verdict Art151CasResult :=
  match f.midYearExemptionMonths with
  | some m =>
      if 12 < m then
        .blocked (.conflict conflictIdArt151InvalidMonths 15103)
      else
        let floorM : Nat := m * f.jan1MinWageBani
        if f.cumulatedRealizedIncomeBani < floorM || m == 0 then
          .value {
            applicableMinFloorBani := floorM
            effectiveBaseBani := 0
            annualCasDueBani := 0
            additionalD212PayableBani := 0
            priorPaymentsNonRefundable := f.casPaidVoluntarilyBani > 0
          }
        else
          let base : Nat := if f.chosenBaseBani < floorM then floorM else f.chosenBaseBani
          let due := applyRateRat casRate (base : Rat)
          let addPay := ratNonneg (due - (f.casWithheldByPayersBani : Rat))
          .value {
            applicableMinFloorBani := floorM
            effectiveBaseBani := (base : Rat)
            annualCasDueBani := due
            additionalD212PayableBani := addPay
            priorPaymentsNonRefundable := true
          }
  | none =>
      if !f.casObligated then
        .value {
          applicableMinFloorBani := 0
          effectiveBaseBani := 0
          annualCasDueBani := 0
          additionalD212PayableBani := 0
          priorPaymentsNonRefundable := f.casPaidVoluntarilyBani > 0
        }
      else
        let mw12 : Nat := 12 * f.jan1MinWageBani
        let mw24 : Nat := 24 * f.jan1MinWageBani
        if f.cumulatedRealizedIncomeBani < mw12 then
          .value {
            applicableMinFloorBani := mw12
            effectiveBaseBani := 0
            annualCasDueBani := 0
            additionalD212PayableBani := 0
            priorPaymentsNonRefundable := f.casPaidVoluntarilyBani > 0
          }
        else
          let reqFloor : Nat := if mw24 ≤ f.cumulatedRealizedIncomeBani then mw24 else mw12
          let base : Nat := if f.chosenBaseBani < reqFloor then reqFloor else f.chosenBaseBani
          let due := applyRateRat casRate (base : Rat)
          let addPay := ratNonneg (due - (f.casWithheldByPayersBani : Rat))
          .value {
            applicableMinFloorBani := reqFloor
            effectiveBaseBani := (base : Rat)
            annualCasDueBani := due
            additionalD212PayableBani := addPay
            priorPaymentsNonRefundable := false
          }

/-- Input facts for `Art. 153(1)-(2)` CASS taxpayer status. -/
structure Art153CassPayerFacts where
  isRoCitizenDomiciledOrResident : Bool
  isForeignerWithResidencePermit : Bool
  isDigitalNomadUnder183Days : Bool          -- Art. 153(1)(b) exclusion
  isEuEeaChCitizenOver3Months : Bool         -- Art. 153(1)(c): > 3 months without foreign insurance
  isEuEeaChFrontierWorkerInRo : Bool         -- Art. 153(1)(d)
  hasValidForeignHealthInsuranceProof : Bool -- Art. 153(2): EU/EEA/CH or bilateral agreement insurance
deriving DecidableEq, Repr

/-- `Art. 153(1)-(2)`: Determine whether an individual has CASS taxpayer status in Romania. -/
def isArt153CassTaxpayer (f : Art153CassPayerFacts) : Bool :=
  if f.hasValidForeignHealthInsuranceProof then false
  else if f.isDigitalNomadUnder183Days then false
  else f.isRoCitizenDomiciledOrResident ||
       f.isForeignerWithResidencePermit ||
       f.isEuEeaChCitizenOver3Months ||
       f.isEuEeaChFrontierWorkerInRo

/-- `Art. 220^8(7)`: PFA CASS cap multiplier is `60 MW` for income years `≤ 2025` and `72 MW` for `≥ 2026`. -/
def pfaCassCapMultiplierForYear (incomeYear : Nat) : Nat :=
  if incomeYear ≤ 2025 then 60 else 72

/-- `Art. 220^8(4)`: Pensioners are exempt from CASS on pension income starting `2028-01-01`. -/
def isArt220_8PensionCassExempt (incomeDay : Day) : Bool :=
  decide (ymd 2028 1 1 ≤ incomeDay)

/-- `Art. 220^8(3)`: Art. 180 opt-in filed on or before `2025-07-31` keeps the `2026-05-25` payment deadline. -/
def art220_8Art180OldDeadlineApplies (optInFilingDay : Day) : Bool :=
  decide (optInFilingDay ≤ ymd 2025 7 31)

/-- Input facts for `Art. 174` Bucket A (independent activities + sports contracts) annual CASS. -/
structure Art174BucketAFacts where
  incomeYear : Nat
  jan1MinWageBani : Nat
  pfaNetIncomeBani : Int                   -- <= 0 triggers Art. 174(2) zero CASS
  sportsGrossBani : Nat                    -- Art. 174(4)-(5)
  sportsCassWithheldBani : Nat             -- Art. 174(10)-(12)
  exemptFrom6MwFloor : Bool                -- Art. 174(7)-(8): salary>=6MW / Bucket B>=6MW / pension / Art.154(1)abef / prior Art.180
  optedArt180SameYear : Bool               -- Art. 174(9): 10% * 6 MW credit
deriving DecidableEq, Repr

/-- Output of `Art. 174` Bucket A annual CASS + sports excess-withholding recapture. -/
structure Art174BucketAResult where
  capMultiplierMW : Nat
  baseBeforeFloorBani : Rat
  cassRegularArt174_1Bani : Rat
  cassFloorTopUpArt174_6Bani : Rat
  totalAnnualCassBani : Rat
  sportsExcessCassRefundBani : Rat         -- Art. 174(11)-(12): refund when withheld > cap
  sportsRecapturePit10Bani : Rat           -- Art. 174(11): 10% PIT due on refunded excess CASS!
  netCassPayableD212Bani : Rat
deriving DecidableEq, Repr

/-- `Art. 174(1)-(12)` & `Art. 220^8(7)`: Compute Bucket A PFA + sports CASS with `60 MW` (2025)
    or `72 MW` (`≥ 2026`) cap, `6 MW` minimum floor (`Art. 174(6)`), floor exemptions (`Art. 174(7)-(8)`),
    same-year `Art. 180` credit (`Art. 174(9)`), and sports excess-withholding refund + 10% PIT recapture (`Art. 174(11)`). -/
def evalArt174BucketACass (f : Art174BucketAFacts) : Art174BucketAResult :=
  let capMult := pfaCassCapMultiplierForYear f.incomeYear
  let mw6 : Rat := (6 * f.jan1MinWageBani : Rat)
  let mwCap : Rat := (capMult * f.jan1MinWageBani : Rat)
  let totalPosBase : Rat := ratNonneg (f.pfaNetIncomeBani : Rat) + (f.sportsGrossBani : Rat)
  if totalPosBase ≤ 0 then
    { capMultiplierMW := capMult
      baseBeforeFloorBani := 0
      cassRegularArt174_1Bani := 0
      cassFloorTopUpArt174_6Bani := 0
      totalAnnualCassBani := 0
      sportsExcessCassRefundBani := 0
      sportsRecapturePit10Bani := 0
      netCassPayableD212Bani := 0 }
  else
    let cappedBase := ratMin totalPosBase mwCap
    let regCass := applyRateRat cassRate cappedBase
    let floorCass := applyRateRat cassRate mw6
    let topUp :=
      if cappedBase < mw6 && !f.exemptFrom6MwFloor && !f.optedArt180SameYear then
        floorCass - regCass
      else 0
    let totalDue :=
      if f.optedArt180SameYear && cappedBase ≤ mw6 then floorCass
      else regCass + topUp
    let maxCapCass := applyRateRat cassRate mwCap
    let excessSports := ratNonneg ((f.sportsCassWithheldBani : Rat) - maxCapCass)
    let recapturePit := applyRateRat pitStandardRate excessSports
    let creditArt180 := if f.optedArt180SameYear then floorCass else 0
    let netPay := ratNonneg (totalDue - (f.sportsCassWithheldBani : Rat) - creditArt180)
    { capMultiplierMW := capMult
      baseBeforeFloorBani := cappedBase
      cassRegularArt174_1Bani := regCass
      cassFloorTopUpArt174_6Bani := topUp
      totalAnnualCassBani := totalDue
      sportsExcessCassRefundBani := excessSports
      sportsRecapturePit10Bani := recapturePit
      netCassPayableD212Bani := netPay }

/-- Input facts for `Art. 174^1` Bucket B (`Art. 155(1)(c)-(h)`) annual CASS (6 / 12 / 24 MW bands). -/
structure Art174_1BucketBFacts where
  jan1MinWageBani : Nat
  cumulatedBucketBNetBani : Nat
  cassWithheldByPayersBani : Nat           -- Art. 174^1(3)-(6)
  optedArt180SameYear : Bool               -- Art. 174^1(10)-(11)
  art180AlreadyCreditedInBucketA : Bool    -- Art. 174^1(10): cannot double-credit Art. 180!
deriving DecidableEq, Repr

/-- Output of `Art. 174^1` Bucket B CASS computation. -/
structure Art174_1BucketBResult where
  bandMultiplierMW : Nat
  annualCassDueBani : Rat
  netCassPayableD212Bani : Rat
  exemptFromD212WhenWithheldMatches : Bool
deriving DecidableEq, Repr

/-- `Art. 174^1(1)-(11)`: Compute Bucket B CASS across the `0 / 6 / 12 / 24 MW` bands, crediting
    payer withholding and (unless already credited in Bucket A) same-year `Art. 180` opt-in CASS. -/
def evalArt174_1BucketBCass (f : Art174_1BucketBFacts) : Art174_1BucketBResult :=
  let mw6 := 6 * f.jan1MinWageBani
  let mw12 := 12 * f.jan1MinWageBani
  let mw24 := 24 * f.jan1MinWageBani
  let bandMult : Nat :=
    if mw24 ≤ f.cumulatedBucketBNetBani then 24
    else if mw12 ≤ f.cumulatedBucketBNetBani then 12
    else if mw6 ≤ f.cumulatedBucketBNetBani then 6
    else 0
  let due := applyRateRat cassRate ((bandMult * f.jan1MinWageBani : Nat) : Rat)
  let art180Credit :=
    if f.optedArt180SameYear && !f.art180AlreadyCreditedInBucketA && bandMult > 0 then
      applyRateRat cassRate (mw6 : Rat)
    else 0
  let netPay := ratNonneg (due - (f.cassWithheldByPayersBani : Rat) - art180Credit)
  let matchesWithheld := (f.cassWithheldByPayersBani : Rat) == due && bandMult > 0
  { bandMultiplierMW := bandMult
    annualCassDueBani := due
    netCassPayableD212Bani := netPay
    exemptFromD212WhenWithheldMatches := matchesWithheld }

/-- `Art. 180(1)-(5)`: Optional CASS for eligible individuals = `10% * 6 * Jan 1 MW`,
    non-recalculable even if subsequently becoming exempt under `Art. 154(1)` (`Art. 180(5)`). -/
def evalArt180OptionalCass (jan1MinWageBani : Nat) : Rat :=
  applyRateRat cassRate ((6 * jan1MinWageBani : Nat) : Rat)

/-- Output of `Art. 182^1` optional CASS for dependants (co-insured persons). -/
structure Art182_1DependantCassResult where
  perDependantCassBani : Rat
  totalCassDueBani : Rat
  tranche1AtFiling25Bani : Rat
  tranche2ByMay25NextYear75Bani : Rat
  tranche2Deadline : Day
deriving DecidableEq, Repr

/-- `Art. 182^1(1)-(4)`: Optional CASS for dependants (`Legea 95/2006 Art. 224(1^2)`):
    `10% * (6 * Jan 1 MW)` per dependant, payable in two tranches: `25%` at D212 filing
    and `75%` by 25 May inclusive of the following year! -/
def evalArt182_1DependantCass (optInYear : Nat) (jan1MinWageBani : Nat)
    (payerOwesOwnCass : Bool) (dependantCount : Nat) : Verdict Art182_1DependantCassResult :=
  if !payerOwesOwnCass || dependantCount == 0 then
    .blocked (.conflict conflictIdArt182_1ZeroDependants 18201)
  else
    let perDep : Rat := applyRateRat cassRate ((6 * jan1MinWageBani : Nat) : Rat)
    let total : Rat := (dependantCount : Rat) * perDep
    let t1 : Rat := applyRateRat dependantCassTranche1Rate total
    let t2 : Rat := applyRateRat dependantCassTranche2Rate total
    .value {
      perDependantCassBani := perDep
      totalCassDueBani := total
      tranche1AtFiling25Bani := t1
      tranche2ByMay25NextYear75Bani := t2
      tranche2Deadline := d212DeadlineDay optInYear
    }

/-- `Art. 216(1)-(4)` cross-border EU/EEA/CH activity profile. -/
inductive CrossBorderEuActivity where
  | salaryRoAndSalaryEu              -- Art. 216(2): CAS + CASS + CAM
  | independentRoAndIndependentEu    -- Art. 216(3): CAS + CASS (NO CAM)
  | salaryRoAndIndependentEu         -- Art. 216(4): CAS + CASS (NO CAM)
deriving DecidableEq, Repr

/-- Output of `Arts. 216 & 218` cross-border EU/EEA/CH social security obligation check. -/
structure Art216CrossBorderResult where
  roLegislationApplies : Bool
  owesCasOnForeignIncome : Bool
  owesCassOnForeignIncome : Bool
  owesCamOnForeignIncome : Bool
  usesSalaryBasesArts139_157_220_4 : Bool
  usesIndependentBasesArts148_170 : Bool
deriving DecidableEq, Repr

/-- `Arts. 216 & 218`: Determine Romanian social contributions due on EU/EEA/CH foreign income
    when competent authorities establish Romanian social security legislation applies. -/
def evalArt216CrossBorderSsc (roLawDeterminedByAuthority : Bool)
    (activity : CrossBorderEuActivity) : Art216CrossBorderResult :=
  if !roLawDeterminedByAuthority then
    { roLegislationApplies := false
      owesCasOnForeignIncome := false
      owesCassOnForeignIncome := false
      owesCamOnForeignIncome := false
      usesSalaryBasesArts139_157_220_4 := false
      usesIndependentBasesArts148_170 := false }
  else match activity with
    | .salaryRoAndSalaryEu =>
        { roLegislationApplies := true
          owesCasOnForeignIncome := true
          owesCassOnForeignIncome := true
          owesCamOnForeignIncome := true
          usesSalaryBasesArts139_157_220_4 := true
          usesIndependentBasesArts148_170 := false }
    | .independentRoAndIndependentEu | .salaryRoAndIndependentEu =>
        { roLegislationApplies := true
          owesCasOnForeignIncome := true
          owesCassOnForeignIncome := true
          owesCamOnForeignIncome := false
          usesSalaryBasesArts139_157_220_4 := false
          usesIndependentBasesArts148_170 := true }

/-!
## 9. Future-Dated `Legea nr. 202/2026` CEI-S & CEI-D Accounts (Strictly Gated `≥ 2027-01-01`)
-/

/-- CEI savings & investment account type (`Legea 202/2026 Art. 3(1)`). -/
inductive CeiAccountType where
  | ceiS   -- Exempt regime (holder-only contributions, withdrawals exempt from PIT & CASS)
  | ceiD   -- Deductible regime (deductible contributions, 10% final PIT on withdrawals, 0 CASS)
deriving DecidableEq, Repr

/-- Contributor role for a CEI contribution (`Legea 202/2026 Art. 5 & Art. 19`). -/
inductive CeiContributorRole where
  | holderPfa                -- Art. 19 pct. 2 (new Art. 68(4^3))
  | holderEmployeePrimaryJob -- Art. 19 pct. 7 (new Art. 78(2)(a)(vii))
  | employerPrimaryJob       -- Art. 19 pct. 4, 15, 16 (Art. 76(4^1)(k), Art. 142(aa^1) pct. 11)
  | holderIndividualOther
deriving DecidableEq, Repr

/-- Input facts for a `Legea 202/2026` CEI contribution evaluation (zero field defaults). -/
structure CeiContributionFacts where
  evalDay : Day
  accountType : CeiAccountType
  contributor : CeiContributorRole
  contributionBani : Nat
  holderAgeYears : Nat
  hasOpenedPensionRights : Bool      -- Art. 5(2): cutoff at pension opening OR age 65, whichever first
  hasJustifyingDocument : Bool       -- Art. 7(1)(c), Art. 78(2)(a)(vii)
  monthlyBaseSalaryBani : Nat        -- Used for employer 33% monthly cap (Art. 142(aa^1))
  other33PctBenefitsUsedBani : Nat
deriving DecidableEq, Repr

/-- Output of a `Legea 202/2026` CEI contribution evaluation. -/
structure CeiContributionResult where
  contributionPermitted : Bool
  taxDeductibleOrExemptBani : Rat
  taxableExcessBenefitBani : Rat
deriving DecidableEq, Repr

/-- `Legea 202/2026 Arts. 3, 5(2), 18, 19, 20`: Evaluate CEI-S / CEI-D contribution tax treatment.
    STRICTLY GATED to `evalDay ≥ 2027-01-01`; blocks before `2027-01-01`! -/
def evalCeiContribution (f : CeiContributionFacts) : Verdict CeiContributionResult :=
  if f.evalDay < legea202_2026_effDay then
    .blocked (.outOfScope outOfScopeIdCeiNotYetInForce)
  else if f.hasOpenedPensionRights || 65 ≤ f.holderAgeYears then
    .value { contributionPermitted := false, taxDeductibleOrExemptBani := 0, taxableExcessBenefitBani := 0 }
  else match f.accountType, f.contributor with
    | .ceiS, .employerPrimaryJob =>
        .blocked (.conflict conflictIdCeiSEmployerContribution 20203)
    | .ceiS, _ =>
        .value { contributionPermitted := true, taxDeductibleOrExemptBani := 0, taxableExcessBenefitBani := 0 }
    | .ceiD, .holderPfa =>
        .value {
          contributionPermitted := true
          taxDeductibleOrExemptBani := (f.contributionBani : Rat)
          taxableExcessBenefitBani := 0
        }
    | .ceiD, .holderEmployeePrimaryJob =>
        let ded := if f.hasJustifyingDocument then (f.contributionBani : Rat) else 0
        .value {
          contributionPermitted := true
          taxDeductibleOrExemptBani := ded
          taxableExcessBenefitBani := 0
        }
    | .ceiD, .employerPrimaryJob =>
        let cap33 := applyRateRat ceiDEmployerCeilingRate (f.monthlyBaseSalaryBani : Rat)
        let remCap := ratNonneg (cap33 - (f.other33PctBenefitsUsedBani : Rat))
        let exemptAmt := ratMin (f.contributionBani : Rat) remCap
        let excessAmt := (f.contributionBani : Rat) - exemptAmt
        .value {
          contributionPermitted := true
          taxDeductibleOrExemptBani := exemptAmt
          taxableExcessBenefitBani := excessAmt
        }
    | .ceiD, .holderIndividualOther =>
        .value { contributionPermitted := true, taxDeductibleOrExemptBani := 0, taxableExcessBenefitBani := 0 }

/-- Input facts for a `Legea 202/2026` CEI withdrawal evaluation (zero field defaults). -/
structure CeiWithdrawalFacts where
  evalDay : Day
  accountType : CeiAccountType
  withdrawalAmountBani : Nat
  holderAgeYears : Nat
  hasOpenedPensionRights : Bool          -- Art. 5(3): withdrawal allowed upon pension rights OR age 65
  isHeirWithdrawalAfterDeath : Bool      -- Art. 11(2)(b): heir lump-sum withdrawal
  adminIsRoResidentOrHasRoPe : Bool      -- Art. 92(c) vs Art. 130(3^2)
deriving DecidableEq, Repr

/-- Output of a `Legea 202/2026` CEI withdrawal evaluation. -/
structure CeiWithdrawalResult where
  withdrawalPermitted : Bool
  finalPitWithheldBani : Rat
  cassDueBani : Rat
  remittanceDayOfNextMonth : Nat
deriving DecidableEq, Repr

/-- `Legea 202/2026 Arts. 3, 5(3), 11, 18, 19 (Arts. 60 pct. 6^1, 96^2, 130(3^2), 155(1)(g)), 20`:
    Evaluate CEI-S / CEI-D withdrawal tax treatment.
    STRICTLY GATED to `evalDay ≥ 2027-01-01`; blocks before `2027-01-01`! -/
def evalCeiWithdrawal (f : CeiWithdrawalFacts) : Verdict CeiWithdrawalResult :=
  if f.evalDay < legea202_2026_effDay then
    .blocked (.outOfScope outOfScopeIdCeiNotYetInForce)
  else
    let permitted := f.isHeirWithdrawalAfterDeath || f.hasOpenedPensionRights || decide (65 ≤ f.holderAgeYears)
    if !permitted then
      .value { withdrawalPermitted := false, finalPitWithheldBani := 0, cassDueBani := 0, remittanceDayOfNextMonth := 0 }
    else match f.accountType with
      | .ceiS =>
          .value { withdrawalPermitted := true, finalPitWithheldBani := 0, cassDueBani := 0, remittanceDayOfNextMonth := 0 }
      | .ceiD =>
          if !f.adminIsRoResidentOrHasRoPe then
            .value { withdrawalPermitted := true, finalPitWithheldBani := 0, cassDueBani := 0, remittanceDayOfNextMonth := 0 }
          else
            let pit := applyRateRat ceiDWithdrawalRate (f.withdrawalAmountBani : Rat)
            .value { withdrawalPermitted := true, finalPitWithheldBani := pit, cassDueBani := 0, remittanceDayOfNextMonth := 25 }

/-!
## 10. Universal Soundness Theorems & Concrete `decide +kernel` Regression Tests
-/

/-- Helper lemma: `ratMin a b ≤ b`. -/
theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split <;> grind

/-- Helper lemma: `ratMin a b ≤ a`. -/
theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split <;> grind

/-- Helper lemma: `0 ≤ ratNonneg x`. -/
theorem ratNonneg_nonneg (x : Rat) : (0 : Rat) ≤ ratNonneg x := by
  unfold ratNonneg
  split <;> grind

/-- Helper lemma: `0 ≤ (n : Rat)` for every `n : Nat`. -/
theorem natCast_rat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  Rat.natCast_nonneg

/-- Helper lemma: `0 ≤ (d : Rat)⁻¹` for every `d : Nat`. -/
theorem natCast_inv_nonneg (d : Nat) : (0 : Rat) ≤ (d : Rat)⁻¹ := by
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

/-- Helper lemma: `0 ≤ applyRateRat r (n : Rat)` for every `Rate` and `n : Nat`. -/
theorem applyRateRat_nat_nonneg (r : Rate) (n : Nat) : (0 : Rat) ≤ applyRateRat r (n : Rat) := by
  unfold applyRateRat Rate.toRat
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg (natCast_inv_nonneg r.den))

/-- Universal Theorem 1 (`Art. 131(4)`): Individual Foreign Tax Credit NEVER exceeds the Romanian tax
    attributable to the foreign income, and `netRoTaxPayableBani ≥ 0`! -/
theorem art131_ftc_never_exceeds_ro_tax (f : Art131ForeignReliefFacts) (res : Art131ForeignReliefResult)
    (h : evalArt131ForeignRelief f = .value res) :
    res.foreignTaxCreditAllowedBani ≤ res.roTaxBeforeReliefBani ∧
    (0 : Rat) ≤ res.netRoTaxPayableBani := by
  unfold evalArt131ForeignRelief at h
  cases hm : f.method with
  | noDttInForce =>
      simp only [hm] at h
      cases h
      have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
      exact ⟨hnn, hnn⟩
  | exemptionMethod =>
      simp only [hm] at h
      by_cases hcat : f.incomeInArt61Category = true
      · simp only [hcat, ↓reduceIte] at h
        cases h
        exact ⟨Rat.le_refl, Rat.le_refl⟩
      · simp only [hcat] at h
        cases h
        have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
        exact ⟨hnn, hnn⟩
  | creditMethod =>
      simp only [hm] at h
      by_cases hcond : (!f.incomeInArt61Category || !f.hasProofForeignTaxPaid) = true
      · simp only [hcond, ↓reduceIte] at h
        cases h
        have hnn := applyRateRat_nat_nonneg f.roTaxRateOnCategory f.foreignIncomeTaxableRoBani
        exact ⟨hnn, hnn⟩
      · simp only [hcond] at h
        cases hp : f.foreignTaxPaidRonBani with
        | none => simp only [hp] at h; cases h
        | some paid =>
            simp only [hp] at h
            cases h
            have hle := ratMin_le_right (paid : Rat)
              (applyRateRat f.roTaxRateOnCategory (f.foreignIncomeTaxableRoBani : Rat))
            exact ⟨hle, by grind⟩

/-- Universal Theorem 2 (`Art. 131(4)`): Under the credit method with paid foreign tax, the allowed
    foreign tax credit NEVER exceeds the foreign tax actually paid in RON. -/
theorem art131_ftc_never_exceeds_foreign_paid (f : Art131ForeignReliefFacts)
    (paid : Nat) (res : Art131ForeignReliefResult)
    (hm : f.method = .creditMethod)
    (hp : f.foreignTaxPaidRonBani = some paid)
    (h : evalArt131ForeignRelief f = .value res) :
    res.foreignTaxCreditAllowedBani ≤ (paid : Rat) := by
  unfold evalArt131ForeignRelief at h
  simp only [hm] at h
  by_cases hcond : (!f.incomeInArt61Category || !f.hasProofForeignTaxPaid) = true
  · simp only [hcond, ↓reduceIte] at h
    cases h
    exact Rat.natCast_nonneg
  · simp only [hcond, hp] at h
    cases h
    exact ratMin_le_left _ _

/-- Universal Theorem 3 (`Art. 123^1`): The 3.5% NGO / cult / scholarship redirection NEVER exceeds
    `3.5%` (`35/1000`) of the annual salary PIT! -/
theorem art123_1_redirection_le_3_5_pct (f : Art123_1RedirectionFacts)
    (res : Art123_1RedirectionResult)
    (h : evalArt123_1Redirection f = .value res) :
    res.redirectedAmountBani ≤ applyRateRat ngoRedirectionMaxRate (f.annualSalaryPitBani : Rat) := by
  unfold evalArt123_1Redirection at h
  by_cases hrate : 35 < f.requestedRatePerMille
  · simp [hrate] at h
  · simp only [hrate, ↓reduceIte] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact applyRateRat_nat_nonneg ngoRedirectionMaxRate f.annualSalaryPitBani
        · split at h
          · cases h; exact applyRateRat_nat_nonneg ngoRedirectionMaxRate f.annualSalaryPitBani
          · split at h
            · cases h; exact applyRateRat_nat_nonneg ngoRedirectionMaxRate f.annualSalaryPitBani
            · cases h
              unfold applyRateRat ngoRedirectionMaxRate Rate.toRat
              have hle : (f.requestedRatePerMille : Rat) ≤ (35 : Rat) := by
                have hn : f.requestedRatePerMille ≤ 35 := by omega
                exact Rat.natCast_le_natCast.mpr hn
              have h1 : (f.annualSalaryPitBani : Rat) * (f.requestedRatePerMille : Rat) ≤
                        (f.annualSalaryPitBani : Rat) * (35 : Rat) :=
                Rat.mul_le_mul_of_nonneg_left hle Rat.natCast_nonneg
              grind

/-- Universal Theorem 4 (`Arts. 72(2) & 72^1(1)`): Standard IP net income after the 40% flat deduction
    ALWAYS equals exactly `60%` (`3/5`) of gross income! -/
theorem art72_ip_net_eq_60_pct (gross : Nat) (ogc : Nat) (bk payeeBk : Bool) :
    (evalIpIncome {
      grossBani := gross
      category := .standardCreator
      ogcFeesBani := ogc
      payerHasBookkeepingObligation := bk
      payeeIsAssociationOrBookkeepingEntity := payeeBk
      optedRealSystemArt73 := false
    }).netIncomeBani = (gross : Rat) * ((60 : Rat) / 100) := by
  simp only [evalIpIncome, applyRateRat, ipFlatDedRate, Rate.toRat, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Universal Theorem 5 (`Arts. 72(4) & 72^1`): Standard IP 10% PIT ALWAYS equals `6%` of gross income! -/
theorem art72_ip_tax_eq_6_pct_gross (gross : Nat) (ogc : Nat) (bk payeeBk : Bool) :
    (evalIpIncome {
      grossBani := gross
      category := .standardCreator
      ogcFeesBani := ogc
      payerHasBookkeepingObligation := bk
      payeeIsAssociationOrBookkeepingEntity := payeeBk
      optedRealSystemArt73 := false
    }).pitDueBani = (gross : Rat) * ((6 : Rat) / 100) := by
  simp only [evalIpIncome, applyRateRat, ipFlatDedRate, pitStandardRate, Rate.toRat,
             Bool.false_eq_true, ↓reduceIte]
  grind

/-- Universal Theorem 6 (`Arts. 84(3), (7) & 84^1(3)`): Standard rental net income after the 20% flat
    deduction ALWAYS equals `80%` of statutory gross! -/
theorem art84_rental_net_eq_80_pct (f : RentalFacts) :
    (evalArt84Rental f).netIncomeBani = (evalArt84Rental f).grossBani * ((80 : Rat) / 100) := by
  simp only [evalArt84Rental, applyRateRat, rentalFlatDedRate, Rate.toRat]
  grind

/-- Universal Theorem 7 (`Art. 68^3(2)`): Short-term accommodation net income after the 30% flat
    deduction ALWAYS equals `70%` of statutory gross! -/
theorem art68_3_accomm_net_eq_70_pct (f : Art68_3AccommFacts) :
    (evalArt68_3Accommodation f).netAnnualIncomeBani =
      (evalArt68_3Accommodation f).statutoryGrossBani * ((70 : Rat) / 100) := by
  simp only [evalArt68_3Accommodation, applyRateRat, shortTermAccommDedRate, Rate.toRat]
  grind

/-- Universal Theorem 8 (`Art. 118(4), (7)`): Carried-forward loss offset NEVER exceeds `70%` of
    positive current net income AND NEVER exceeds the eligible 5-year loss pool. -/
theorem art118_loss_used_bounded (currentYear : Nat) (currentNetBani : Int)
    (priorLosses : List PriorLossItem) :
    let r := evalArt118LossCarryforward currentYear currentNetBani priorLosses
    r.lossOffsetUsedBani ≤ r.annualCap70Bani ∧
    r.lossOffsetUsedBani ≤ r.eligibleLossPoolBani := by
  dsimp only [evalArt118LossCarryforward]
  exact ⟨ratMin_le_right _ _, ratMin_le_left _ _⟩

/-- Universal Theorem 9 (`Art. 182^1(4)`): The 25% filing tranche and 75% May-25 tranche of
    dependant optional CASS ALWAYS sum to the exact total CASS due! -/
theorem art182_1_tranches_sum_to_total (optInYear jan1MW depCount : Nat)
    (res : Art182_1DependantCassResult)
    (h : evalArt182_1DependantCass optInYear jan1MW true depCount = .value res) :
    res.tranche1AtFiling25Bani + res.tranche2ByMay25NextYear75Bani = res.totalCassDueBani := by
  unfold evalArt182_1DependantCass at h
  split at h
  · cases h
  · cases h
    simp only [applyRateRat, dependantCassTranche1Rate, dependantCassTranche2Rate, Rate.toRat]
    grind

/-- Universal Theorem 10 (`Legea 202/2026 Arts. 18 & 20`): ANY CEI-S / CEI-D contribution evaluated
    before `2027-01-01` is strictly blocked as not-yet-in-force! -/
theorem cei_contrib_blocked_before_2027 (f : CeiContributionFacts)
    (hbefore : f.evalDay < ymd 2027 1 1) :
    evalCeiContribution f = .blocked (.outOfScope outOfScopeIdCeiNotYetInForce) := by
  unfold evalCeiContribution legea202_2026_effDay
  simp [hbefore]

/-- Universal Theorem 11 (`Legea 202/2026 Arts. 18 & 20`): ANY CEI-S / CEI-D withdrawal evaluated
    before `2027-01-01` is strictly blocked as not-yet-in-force! -/
theorem cei_withdrawal_blocked_before_2027 (f : CeiWithdrawalFacts)
    (hbefore : f.evalDay < ymd 2027 1 1) :
    evalCeiWithdrawal f = .blocked (.outOfScope outOfScopeIdCeiNotYetInForce) := by
  unfold evalCeiWithdrawal legea202_2026_effDay
  simp [hbefore]

/-- Universal Theorem 12 (`Art. 59(7)`): A Romanian-domiciled individual moving residence to a
    non-DTT state remains worldwide-taxed through `changeYear + 3` and becomes RO-source-only at `changeYear + 4`. -/
theorem art59_non_dtt_three_year_tail (changeYear : Nat) (d : Day) :
    evalArt59PitScope { status := .roDomiciledMovedToNonDttState changeYear, evalDay := d, evalYear := changeYear + 3 } = .value .worldwide ∧
    evalArt59PitScope { status := .roDomiciledMovedToNonDttState changeYear, evalDay := d, evalYear := changeYear + 4 } = .value .roSourceOnly := by
  unfold evalArt59PitScope
  constructor
  · simp
  · have h : ¬(changeYear + 4 ≤ changeYear + 3) := by omega
    simp [h]

/-- Universal Theorem 13 (`Art. 151(3)`): Mid-year CAS-exempt taxpayer whose realized income is
    strictly below `months * Jan 1 MW` owes ZERO CAS for the year. -/
theorem art151_midyear_proration_zero_below_floor (f : Art151CasFacts) (m : Nat)
    (hm : f.midYearExemptionMonths = some m) (hm12 : m ≤ 12)
    (hlt : f.cumulatedRealizedIncomeBani < m * f.jan1MinWageBani) :
    ∃ res, evalArt151Cas f = .value res ∧ res.annualCasDueBani = 0 := by
  unfold evalArt151Cas
  rw [hm]
  have hnot : ¬(12 < m) := by omega
  simp [hnot, hlt]

/-- Universal Theorem 14 (`Art. 174(2)`): A PFA with zero or negative net income and zero sports
    gross owes ZERO Bucket A CASS. -/
theorem art174_loss_zero_cass (f : Art174BucketAFacts)
    (hnet : f.pfaNetIncomeBani ≤ 0) (hsports : f.sportsGrossBani = 0) :
    (evalArt174BucketACass f).totalAnnualCassBani = 0 := by
  unfold evalArt174BucketACass ratNonneg
  have h0 : (f.pfaNetIncomeBani : Rat) ≤ (0 : Rat) := Rat.intCast_nonpos.mpr hnet
  simp only [h0, hsports, ↓reduceIte]
  have hle : ((0 : Rat) + 0) ≤ 0 := by decide +kernel
  simp [hle]

/-- Universal Theorem 15 (`Art. 62`): The `Art. 62` catalogue contains all 27 distinct letters (`a`–`z` + `o^1`). -/
theorem art62_catalogue_27_distinct :
    allArt62Letters.length = 27 ∧ uniqueKeys allArt62Letters = true := by
  decide +kernel

/-!
### Concrete `decide +kernel` Regression Suite (Covering Every Statutory Area)
-/

/-- Concrete Test 1 (`Art. 59`): Non-DTT 3-year tail (2025 move -> 2028 worldwide, 2029 RO-source-only)
    and DTT vital-interest override. -/
theorem test_art59_scope_cases :
    evalArt59PitScope { status := .roDomiciledMovedToNonDttState 2025, evalDay := ymd 2028 6 1, evalYear := 2028 } = .value .worldwide ∧
    evalArt59PitScope { status := .roDomiciledMovedToNonDttState 2025, evalDay := ymd 2029 1 1, evalYear := 2029 } = .value .roSourceOnly ∧
    evalArt59PitScope { status := .foreignResidentVitalInterests true, evalDay := ymd 2026 3 1, evalYear := 2026 } = .value .dttGoverns := by
  decide +kernel

/-- Concrete Test 2 (`Art. 62` & `Art. 63`): Metal-scrap carve-out on `Art. 62(f)`, fiducie transfer
    to constituent (non-taxable) vs third-party beneficiary (10% Cap. X). -/
theorem test_art62_and_art63_fiducie :
    isArt62NonTaxable { letter := .litF, isFerrousOrNonFerrousMetalScrap := true, isInsuranceContractGain := false, isSecuritiesOrGoldGain := false, hasReciprocity := true, hasMaeConfirmation := true } = false ∧
    isArt62NonTaxable { letter := .litO1, isFerrousOrNonFerrousMetalScrap := false, isInsuranceContractGain := false, isSecuritiesOrGoldGain := false, hasReciprocity := false, hasMaeConfirmation := false } = true ∧
    (evalArt63Fiducie (.transferFiduciaryToBeneficiary true 5000000 100000)).pitDueBani = 0 ∧
    (evalArt63Fiducie (.transferFiduciaryToBeneficiary false 5000000 100000)).pitDueBani = 500000 := by
  decide +kernel

/-- Concrete Test 3 (`Art. 68(5)(n)`): FX non-bank loan interest blocks with `.unresolvedRef`
    pointing to repealed `Art. 27(7)(b)`. -/
theorem test_art68_fx_interest_unresolved_and_caps :
    evalArt68DeductionCaps {
      grossIncomeBani := 10000000
      fullyDeductibleOtherExpensesBani := 2000000
      privateScholarshipsBani := 500000
      protocolExpensesBani := 200000
      staffSalariesBani := 0
      socialExpensesBani := 0
      voluntaryPensionBani := 0
      occupationalPensionBani := 0
      peppContributionBani := 0
      voluntaryHealthBani := 0
      profAssocDuesBani := 0
      mandatoryProfOrgBani := 0
      gymSubscriptionBani := 0
      personalEtfAcqBani := 0
      vehicleExpensesBani := 0
      vehicleExclusiveOrExempt := false
      ronNonBankInterestBani := 0
      ronNonBankBnrCapBani := 0
      hasFxNonBankInterest := true
      bnrRateEur := none
    } = .blocked (.unresolvedRef unresolvedRefIdArt68_5_n) := by
  decide +kernel

/-- Concrete Test 4 (`Art. 68^1` Sports & `Art. 68^2` ANRP): Sports 10% applies to `gross - CASS`,
    ANRP 10% advance by CEC Bank credited against annual PIT. -/
theorem test_art68_1_sports_and_art68_2_anrp :
    (evalArt68_1Sports { grossPaymentBani := 1000000, cassWithheldAtSourceBani := 100000, payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false }).finalPitWithheldBani = 90000 ∧
    (evalArt68_2Anrp { grossPaymentBani := 2000000, isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 4, annualRealSystemPitDueBani := 150000 }).advanceWithheldByCecBankBani = 200000 ∧
    (evalArt68_2Anrp { grossPaymentBani := 2000000, isOriginalOwnerOrHeir := false, art7CriteriaMetCount := 4, annualRealSystemPitDueBani := 150000 }).annualSettlementDiffBani = -50000 := by
  decide +kernel

/-- Concrete Test 5 (`Art. 68^3` & `Art. 85`): Platform commission excluded, 30% flat deduction, 10% PIT,
    and `Art. 85` rejects 8 rooms as outside `Art. 85` (`Art. 68^3`). -/
theorem test_art68_3_and_art85_short_term :
    (evalArt68_3Accommodation { grossReceiptsBani := 1200000, platformCommissionRetainedBani := 200000 }).finalAnnualPitBani = 70000 ∧
    evalArt85ShortTermRooms { roomsCount := 8, grossReceiptsBani := 1000000, platformCommissionRetainedBani := 0 } = .blocked (.outOfScope outOfScopeIdArt85Over7Rooms) := by
  decide +kernel

/-- Concrete Test 6 (`Arts. 69, 69^1, 69^2`): EUR 25,000 threshold forces real system, 2-year opt-in lock-in,
    and `12 * MW` minimum norm floor enforcement. -/
theorem test_art69_norm_eligibility_and_floor :
    evalArt69NormEligibility {
      isLiberalProfession := false, inNomenclatorCaen := true, hasMixedNonNormActivity := false
      priorYearGrossBani := 13000000, priorYearBnrAnnualAvg := some { ron4 := 50000, pos := by omega }
      optedRealSystemYear := none, evalYear := 2026, filedReturnToNormRequest := false
    } = .value .mandatoryRealSystem ∧
    evalArt69NormEligibility {
      isLiberalProfession := false, inNomenclatorCaen := true, hasMixedNonNormActivity := false
      priorYearGrossBani := 1000000, priorYearBnrAnnualAvg := none
      optedRealSystemYear := some 2025, evalYear := 2026, filedReturnToNormRequest := true
    } = .value .optedRealSystemLocked ∧
    evalArt69NormTax {
      publishedNormsBani := [3000000], jan1MinWageBani := 405000
      activeDaysInYear := 365, totalDaysInYear := 365, correctionFactorNum := 100, correctionFactorDen := 100
    } = .value { flooredSumNormBani := 4860000, adjustedNormBani := 4860000, annualPitBani := 486000 } := by
  decide +kernel

/-- Concrete Test 7 (`Arts. 72, 84, 84^1`): IP 40% flat vs heirs OGC-only, and Art. 84^1 cash vs in-kind exception. -/
theorem test_art72_ip_and_art84_rental :
    (evalIpIncome { grossBani := 1000000, category := .standardCreator, ogcFeesBani := 0, payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false, optedRealSystemArt73 := false }).pitDueBani = 60000 ∧
    (evalIpIncome { grossBani := 1000000, category := .heirsExploitation, ogcFeesBani := 100000, payerHasBookkeepingObligation := true, payeeIsAssociationOrBookkeepingEntity := false, optedRealSystemArt73 := false }).pitDueBani = 90000 ∧
    (evalArt84Rental { channel := .legalPersonPayerCashArt84_1, contractualRentBani := 500000, landlordExpensesPaidByTenantBani := 0 }).withheldFinalByPayer = true ∧
    (evalArt84Rental { channel := .legalPersonPayerInKindOrDepositArt84_1_8, contractualRentBani := 500000, landlordExpensesPaidByTenantBani := 0 }).requiresD212ByLandlord = true := by
  decide +kernel

/-- Concrete Test 8 (`Art. 118` & `Art. 123^1`): 70% loss cap + 5-year expiry AND 3.5% NGO redirection
    (registered passes, unregistered MUST be refused). -/
theorem test_art118_loss_and_art123_1_redirection :
    (evalArt118LossCarryforward 2026 1000000 [{ originYear := 2020, remainingBani := 500000 }, { originYear := 2023, remainingBani := 900000 }]).lossOffsetUsedBani = 700000 ∧
    (evalArt118LossCarryforward 2026 1000000 [{ originYear := 2020, remainingBani := 500000 }, { originYear := 2023, remainingBani := 900000 }]).expiredDefinitiveLossBani = 500000 ∧
    evalArt123_1Redirection {
      isSalaryOrAssimilatedArt78_82 := true, annualSalaryPitBani := 1000000, requestedRatePerMille := 35
      durationYears := 2, beneficiaryInAnafRegistry := true, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 25, incomeYear := 2026, viaEmployerWithholdingOption := false
    } = .value { permitted := true, redirectedAmountBani := 35000, mustRefuseUnregistered := false, forfeitedLateFiling := false } ∧
    evalArt123_1Redirection {
      isSalaryOrAssimilatedArt78_82 := true, annualSalaryPitBani := 1000000, requestedRatePerMille := 35
      durationYears := 1, beneficiaryInAnafRegistry := false, alreadyRedirectedSamePeriodSource := false
      filingDay := ymd 2027 5 20, incomeYear := 2026, viaEmployerWithholdingOption := true
    } = .value { permitted := false, redirectedAmountBani := 0, mustRefuseUnregistered := true, forfeitedLateFiling := false } := by
  decide +kernel

/-- Concrete Test 9 (`Art. 131` FTC & `Art. 128` EEA): Foreign tax credit capped at Romanian tax (`10% * 10000 = 1000`,
    even when `2500` paid abroad -> credit = `1000`, net RO tax = `0`). -/
theorem test_art131_ftc_cap_and_art128_eea :
    evalArt131ForeignRelief {
      method := .creditMethod, incomeInArt61Category := true, hasProofForeignTaxPaid := true
      foreignIncomeTaxableRoBani := 1000000, roTaxRateOnCategory := pitStandardRate, foreignTaxPaidRonBani := some 250000
    } = .value { roTaxBeforeReliefBani := 100000, foreignTaxCreditAllowedBani := 100000, netRoTaxPayableBani := 0, mustDeclareInD212 := true } ∧
    evalArt128EuEeaDeductionEligibility { isEuMemberResident := false, isEeaNonEuResident := true, hasRoInfoExchangeInstrument := false, hasJustifyingDocuments := true, alreadyDeductedInHomeState := false } = false := by
  decide +kernel

/-- Concrete Test 10 (`Art. 182^1` Dependant CASS & `Art. 220^8` Transitional):
    1 dependant at MW 4,050 RON (`405,000` bani) -> total `2,430` RON (`243,000` bani),
    25% tranche = `607.50` RON (`60,750` bani), 75% tranche = `1,822.50` RON (`182,250` bani);
    pensioner CASS exempt starting `2028-01-01`; 2025 cap 60 MW vs 2026 cap 72 MW. -/
theorem test_art182_1_dependant_cass_and_art220_8 :
    evalArt182_1DependantCass 2026 405000 true 1 = .value {
      perDependantCassBani := 243000
      totalCassDueBani := 243000
      tranche1AtFiling25Bani := 60750
      tranche2ByMay25NextYear75Bani := 182250
      tranche2Deadline := ymd 2027 5 25
    } ∧
    isArt220_8PensionCassExempt (ymd 2027 12 31) = false ∧
    isArt220_8PensionCassExempt (ymd 2028 1 1) = true ∧
    pfaCassCapMultiplierForYear 2025 = 60 ∧
    pfaCassCapMultiplierForYear 2026 = 72 := by
  decide +kernel

/-- Concrete Test 11 (`Legea 202/2026` CEI-S & CEI-D 2027-01-01 Gate):
    Blocked on `2026-12-31`, active on `2027-01-01`: CEI-S withdrawal = 0 PIT & 0 CASS;
    CEI-D withdrawal = 10% final PIT & 0 CASS; CEI-S employer contribution = conflict! -/
theorem test_legea_202_2026_cei_2027_gate :
    evalCeiWithdrawal {
      evalDay := ymd 2026 12 31, accountType := .ceiD, withdrawalAmountBani := 1000000
      holderAgeYears := 66, hasOpenedPensionRights := true, isHeirWithdrawalAfterDeath := false
      adminIsRoResidentOrHasRoPe := true
    } = .blocked (.outOfScope outOfScopeIdCeiNotYetInForce) ∧
    evalCeiWithdrawal {
      evalDay := ymd 2027 1 1, accountType := .ceiD, withdrawalAmountBani := 1000000
      holderAgeYears := 66, hasOpenedPensionRights := true, isHeirWithdrawalAfterDeath := false
      adminIsRoResidentOrHasRoPe := true
    } = .value { withdrawalPermitted := true, finalPitWithheldBani := 100000, cassDueBani := 0, remittanceDayOfNextMonth := 25 } ∧
    evalCeiWithdrawal {
      evalDay := ymd 2027 1 1, accountType := .ceiS, withdrawalAmountBani := 1000000
      holderAgeYears := 66, hasOpenedPensionRights := true, isHeirWithdrawalAfterDeath := false
      adminIsRoResidentOrHasRoPe := true
    } = .value { withdrawalPermitted := true, finalPitWithheldBani := 0, cassDueBani := 0, remittanceDayOfNextMonth := 0 } ∧
    evalCeiContribution {
      evalDay := ymd 2027 1 1, accountType := .ceiS, contributor := .employerPrimaryJob
      contributionBani := 50000, holderAgeYears := 35, hasOpenedPensionRights := false
      hasJustifyingDocument := true, monthlyBaseSalaryBani := 1000000, other33PctBenefitsUsedBani := 0
    } = .blocked (.conflict conflictIdCeiSEmployerContribution 20203) := by
  decide +kernel

/-- Concrete Test 12 (`Arts. 151, 174, 174^1, 216`): Sports excess CASS over 72 MW cap triggers
    refund + 10% PIT recapture; cross-border EU independent income owes CAS + CASS (NO CAM). -/
theorem test_titleV_sports_recapture_and_eu_crossborder :
    let mw := 405000
    let r := evalArt174BucketACass {
      incomeYear := 2026, jan1MinWageBani := mw, pfaNetIncomeBani := 0
      sportsGrossBani := 80 * mw, sportsCassWithheldBani := 8 * mw
      exemptFrom6MwFloor := false, optedArt180SameYear := false
    }
    r.sportsExcessCassRefundBani = 324000 ∧
    r.sportsRecapturePit10Bani = 32400 ∧
    (evalArt216CrossBorderSsc true .independentRoAndIndependentEu).owesCamOnForeignIncome = false ∧
    (evalArt216CrossBorderSsc true .salaryRoAndSalaryEu).owesCamOnForeignIncome = true := by
  decide +kernel

end RoFiscal.L2.PitSscResidual_SpecA
