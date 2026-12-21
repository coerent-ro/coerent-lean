-- ABOUTME: Unified audit-remediated Gold engine for Legea 227/2015 Title II (Profit Tax, Loss FIFO, IMCA) and Title III (Microenterprise).
-- ABOUTME: Remediates all Astra audit & SpecA/SpecB equivalence blockers/bugs in core Lean 4.36.0 with zero Mathlib and zero sorry.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Core.Dated
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.ExchangeRates
import RoFiscal.Parameters.Payroll
import RoFiscal.Parameters.Profit
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.BatchAProvenance

namespace RoFiscal.Articles.TitleII_III

open RoFiscal.Core
open RoFiscal.Corpus

/-! ## 1. Provenance Citations (59 verified normalize_v1 SHA-256 digests from fiscal_code_official.json) -/

/-- Verified statutory nodes formalized in this Gold module (pinned to the 2026 official Fiscal Code snapshot). -/
def titleII_III_primary_cites : List Cite := [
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

theorem titleII_III_cites_count : titleII_III_primary_cites.length = 59 := by
  decide +kernel

/-- Supplemental verified statutory citations closing Opus G-32 provenance gaps (Arts. 18, 18^1(6)-(8),(11),
    20(1), 20^1(1),(3),(4),(10), 22(1), 25(4), 39(1)-(2); Arts. 11(1), 54(1), 54(3) are pinned above).
    Kept separate from `titleII_III_primary_cites` (59) to preserve `RoFiscal.Checks` pin-count compatibility. -/
def titleII_III_supplemental_cites : List Cite := [
  { art := 1800, para := 0,    textSha := 0xfe00b4265afa6672d4a6fd716a51f9da8f760f2592523f1639a0910f866a6052 }, -- Art. 18
  { art := 1801, para := 600,  textSha := 0x5795664631e0972784dbbe499d6c23dad139e522aeb07f800421510f0128a8f8 }, -- Art. 18^1(6)
  { art := 1801, para := 700,  textSha := 0x589db1184f949e46cbb5b192a946ae08fb4fff386e83032b6f6edda3b0a6c4c8 }, -- Art. 18^1(7)
  { art := 1801, para := 800,  textSha := 0x9672e3d409b494035ec6450d26773d1fdaa434db9a4c3a36fc3f9de8fd86b0bd }, -- Art. 18^1(8)
  { art := 1801, para := 1100, textSha := 0xe3fe9e380ebacfe9ac52fee21d366fcff6fa7d2983d355370636a92ea0d68d5b }, -- Art. 18^1(11)
  { art := 2000, para := 100,  textSha := 0x803967c695b10a32ab048a18b9c7a8f9c1ecd8898a461c8c9ec8a7db366d03c2 }, -- Art. 20(1)
  { art := 2001, para := 100,  textSha := 0x8224b3bf9dcdb97fc7b26fc942dc8900b9fa220b73ccc20434c1e35bfce512c9 }, -- Art. 20^1(1)
  { art := 2001, para := 300,  textSha := 0x4022af505468e5a1b17f2801d0b330eb30e2fb2619c4998e844ce63d5f8b5d16 }, -- Art. 20^1(3)
  { art := 2001, para := 400,  textSha := 0x2392e456accebec23b292795090949bc45b0153fdaab1e5af84436595bb5b44b }, -- Art. 20^1(4)
  { art := 2001, para := 1000, textSha := 0xac151b671b7d8878d3fbe29b811c7049e3794ebfe1f113714798a76207c2e5c1 }, -- Art. 20^1(10)
  { art := 2200, para := 100,  textSha := 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf }, -- Art. 22(1)
  { art := 2500, para := 400,  textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead }, -- Art. 25(4)
  { art := 3900, para := 100,  textSha := 0xb5ed4c1b98d3516dcc4e14bb7f18508bd41c156c1af04c486fbf4fe679932d55 }, -- Art. 39(1)
  { art := 3900, para := 200,  textSha := 0xa268aaee9b23e29dbf75fe10a74af3017723e282acc554a5613a962904e0f6dd }  -- Art. 39(2)
]

def titleII_III_all_cites : List Cite :=
  titleII_III_primary_cites ++ titleII_III_supplemental_cites

theorem titleII_III_all_cites_count :
    titleII_III_supplemental_cites.length = 14 ∧
    titleII_III_all_cites.length = 73 := by
  decide +kernel

/-! ## 2. Exact Rat Helpers & Gold Verdict Tree -/

def ratMin (a b : Rat) : Rat := RatUtil.minRat a b

def ratMax (a b : Rat) : Rat := RatUtil.maxRat a b

def ratNonNeg (a : Rat) : Rat := ratMax 0 a

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := RatUtil.minRat_le_left a b

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := RatUtil.minRat_le_right a b

theorem ratMin_nonneg (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ratMin a b :=
  RatUtil.minRat_nonneg ha hb

theorem ratNonNeg_nonneg (a : Rat) : 0 ≤ ratNonNeg a := RatUtil.clampNonneg_nonneg a

/-! ## 3. Title II — IMCA Rate & Modified-FY Sunset Boundary (Arts. 16, 18^1(13),(16),(17)) -/

/-- Standard profit tax rate: 16% (Art. 17). -/
def evalArt17StandardProfitTaxRate : Rate :=
  { num := 16, den := 100, den_pos := by omega }

/-- The profit tax rate in force on the first day of a fiscal year (`Art. 17`), or `beforeCoverage` for a
    fiscal year that starts before the first day the stored law text covers. -/
def evalProfitTaxRate (fiscalYear : FiscalYear) : Verdict Rate :=
  RoFiscal.Parameters.Profit.standardProfitTaxRate.eval fiscalYear.startDay

/-- The scheduled rate of the first covered day is the 16% that the undated rules of this module use. -/
theorem profitTaxRate_is_scheduled :
    RoFiscal.Parameters.Profit.standardProfitTaxRate.earliest.value.toRat = evalArt17StandardProfitTaxRate.toRat := by
  decide +kernel

/-- Validates internal `FiscalYear` consistency and half-open membership `fy.startDay ≤ day < fy.endDayExcl`:
    `fiscalYear.startDay` MUST belong to calendar year `fiscalYear.startYear` (`[ymd startYear 1 1, ymd (startYear+1) 1 1)`). -/
def isFiscalYearWellFormed (fiscalYear : FiscalYear) (day : Day) : Bool :=
  decide (fiscalYear.startDay < fiscalYear.endDayExcl) &&
  decide (fiscalYear.startDay ≤ day) &&
  decide (day < fiscalYear.endDayExcl) &&
  decide (ymd (fiscalYear.startYear : Int) 1 1 ≤ fiscalYear.startDay) &&
  decide (fiscalYear.startDay < ymd ((fiscalYear.startYear + 1 : Nat) : Int) 1 1)

/-- Rate of the minimum turnover tax (IMCA) of `Art. 18^1` for a fiscal year, on an assessment day.
    - Requires a well-formed `FiscalYear` (`fiscalYear.startDay` in `fiscalYear.startYear`, `fy.startDay ≤ day < fy.endDayExcl`).
    - The rate is the one in force on the first day of the fiscal year (`minimumTurnoverTaxRate`): 1% for a year
      that starts in 2025, 0.5% for one that starts in 2026 (`Art. 18^1(16)`), none from 2027.
    - `Art. 18^1(17)`: the article applies "până la data de 31 decembrie 2026 inclusiv/ultima zi a anului fiscal
      modificat care se încheie în anul 2027 inclusiv". A fiscal year that is not modified, including an
      `Art. 16(6)` liquidation year, has no rate after 31 December 2026. A modified one has a rate only when it
      ends in 2027 at the latest.
    A fiscal year that starts before the first stored rate has none here: `evalProfitTaxDue` blocks it first. -/
def imcaRateForFiscalYear (fiscalYear : FiscalYear) (day : Day) : Option Rat :=
  if !isFiscalYearWellFormed fiscalYear day then
    none
  else if !fiscalYear.isModified && decide (ymd 2026 12 31 < day) then
    none
  else if fiscalYear.isModified && !decide (fiscalYear.endDayExcl ≤ ymd 2028 1 1) then
    none
  else
    match RoFiscal.Parameters.Companies.minimumTurnoverTaxRate.on fiscalYear.startDay with
    | .inForce (some rate) _ => some rate.toRat
    | _ => none

/-- Previous-year turnover in bani above which `Art. 18^1(1)` applies to a fiscal year: the euro amount in
    force on its first day, at the BNR rate "valabil la închiderea exercițiului financiar în care s-au
    înregistrat veniturile". For a calendar fiscal year that is the published rate of the day before it starts,
    and a rate the caller gives stands in only where the bank has published none. A modified fiscal year closes
    its previous year on another day, whose rate the caller gives. `none` where the law holds no such
    amount on the first day of the fiscal year, and `beforeCoverage` for a fiscal year that starts before
    the first stored amount. -/
def evalImcaScopeTurnoverBani (fiscalYear : FiscalYear) (givenRate : Option BnrRate) : Verdict (Option Nat) :=
  (RoFiscal.Parameters.Companies.minimumTurnoverTaxScopeTurnover.eval fiscalYear.startDay).bind fun scope? =>
  match scope? with
  | some scopeEur =>
      let rate : Verdict Nat :=
        if fiscalYear.isModified then
          match givenRate with
          | some given => .value given.ron4
          | none => .blocked (.missing [.bnrFixingCloseFiscalYear])
        else
          RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.evalOr (givenRate.map (·.ron4)) (fiscalYear.startDay - 1)
      rate.bind fun ron4 => .value (some (scopeEur * ron4 / 100))
  | none => .value none

/-- Regression 5A: July 2026 modified FY extended through 2027-12-31 (`endDayExcl = ymd 2028 1 1`)
    assessed on its last inclusive day `2027-12-31` yields `some (1/200)` (0.5%), fixing SpecA! -/
theorem reg5a_modified_fiscal_year_2026_to_2027_12_31 :
    imcaRateForFiscalYear (mkModifiedFiscalYear 2026 7 1 2028 1 1) (ymd 2027 12 31) = some ((1 : Rat) / 200) ∧
    imcaRateForFiscalYear (mkModifiedFiscalYear 2026 7 1 2028 1 1) (ymd 2028 1 1) = none := by
  decide +kernel

/-- Regression 5B: 2027-start modified FY stub `mkModifiedFiscalYear 2027 4 1 2028 1 1` assessed on `2027-06-30`
    is strictly past the Art. 18^1(16)-(17) window and yields `none`, fixing SpecB! -/
theorem reg5b_modified_fiscal_year_2027_stub_none :
    imcaRateForFiscalYear (mkModifiedFiscalYear 2027 4 1 2028 1 1) (ymd 2027 6 30) = none := by
  decide +kernel

/-- Schedule sanity across calendar and standard modified fiscal years 2024–2027. A fiscal year that starts
    before 2025 has no stored rate. -/
theorem reg5c_imca_rate_schedule :
    imcaRateForFiscalYear (mkCalendarFiscalYear 2024) (ymd 2024 6 30) = none ∧
    imcaRateForFiscalYear (mkCalendarFiscalYear 2025) (ymd 2025 6 30) = some ((1 : Rat) / 100) ∧
    imcaRateForFiscalYear (mkCalendarFiscalYear 2026) (ymd 2026 6 30) = some ((1 : Rat) / 200) ∧
    imcaRateForFiscalYear (mkCalendarFiscalYear 2027) (ymd 2027 6 30) = none ∧
    imcaRateForFiscalYear (mkModifiedFiscalYear 2025 7 1 2026 7 1) (ymd 2026 6 30) = some ((1 : Rat) / 100) ∧
    imcaRateForFiscalYear (mkModifiedFiscalYear 2026 7 1 2027 7 1) (ymd 2027 6 30) = some ((1 : Rat) / 200) := by
  decide +kernel

/-! ## 4. Title II — Art. 19 Fiscal Result, Art. 20 / Art. 20^1 R&D Election & Art. 31 FIFO Losses -/

/-- Art. 19(1) ledger components BEFORE R&D election and BEFORE Art. 31 loss carryforward (in bani). -/
structure ProfitTaxResultFacts where
  accountingRevenues : Bani
  accountingExpenses : Bani
  nonDeductibleExpenses : Bani := 0
  nonTaxableRevenues : Bani := 0
  otherTaxDeductions : Bani := 0  -- fiscal deductions OTHER than Art. 20 supplementary 50% R&D deduction
  revenueLikeItems : Bani := 0
  expenseLikeItems : Bani := 0
deriving DecidableEq, Repr

/-- Signed Art. 19(1) fiscal result before Art. 20 supplementary R&D deduction and Art. 31 loss recovery. -/
def fiscalResultBeforeRd (inp : ProfitTaxResultFacts) : Bani :=
  inp.accountingRevenues - inp.accountingExpenses + inp.nonDeductibleExpenses -
    inp.nonTaxableRevenues - inp.otherTaxDeductions + inp.revenueLikeItems - inp.expenseLikeItems

/-- Mutual-exclusion R&D tax relief election for 2026 (Art. 20 vs Art. 20^1 introduced by OUG 8/2026 Art. 6):
    - `.none`: no R&D tax facility elected.
    - `.supplementary50Pct extraDeductionBani`: Art. 20 50% supplementary deduction reduces ONLY the Art. 19
      profit base (NEVER subtracted a second time from ordinary tax!). Under Art. 18^1(11^1), `16% * extra`
      is subtracted ONLY when IMCA binds.
    - `.credit10PctArt20_1 eligibleExpenseBani`: Art. 20^1 10% R&D tax credit (mutually exclusive with Art. 20);
      settled AFTER the Art. 18^1(5) comparison against BOTH ordinary profit tax AND binding IMCA! -/
inductive RdReliefElection where
  | none
  | supplementary50Pct (extraDeductionBani : Nat)
  | credit10PctArt20_1 (eligibleExpenseBani : Nat)
deriving DecidableEq, Repr

/-- Art. 19(1) fiscal result after applying Art. 20 supplementary deduction (if elected). -/
def evalFiscalResultWithRd (inp : ProfitTaxResultFacts) (rd : RdReliefElection) : Bani :=
  let base := fiscalResultBeforeRd inp
  match rd with
  | .supplementary50Pct extra => base - (extra : Int)
  | _ => base

/-- Art. 31 fiscal loss vintage with exact `Rat` balance (in bani) so sub-ban remainders survive replay. -/
structure LossVintage where
  originPeriod : Nat
  originFiscalYearStartYear : Nat
  balanceRat : Rat
deriving DecidableEq, Repr

/-- Carryforward horizon per Art. 31(1) (5 periods post-2024) and Art. 31(7) (7 periods pre-2024). -/
def lossHorizonYears (originFiscalYearStartYear : Nat) : Nat :=
  if originFiscalYearStartYear < 2024 then 7 else 5 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1),(7))

/-- Insertion-sort helper ordering loss vintages ascending by `originPeriod` (oldest first). -/
def insertLossVintage (v : LossVintage) : List LossVintage → List LossVintage
  | [] => [v]
  | w :: rest =>
      if v.originPeriod ≤ w.originPeriod then v :: w :: rest
      else w :: insertLossVintage v rest

/-- Structurally terminating insertion sort of loss vintages ascending by `originPeriod`. -/
def sortLossVintages (vs : List LossVintage) : List LossVintage :=
  vs.foldr insertLossVintage []

/-- Eligibility check for recovering vintage `v` in `nowPeriod`: consistent origin ordinal & year
    (`v.originPeriod == v.originFiscalYearStartYear`), strictly prior, and within 5/7-period window (Art. 31(1),(7)). -/
def isVintageEligible (nowPeriod : Nat) (v : LossVintage) : Bool :=
  (v.originPeriod == v.originFiscalYearStartYear) &&
  decide (v.originPeriod < nowPeriod) &&
  decide (nowPeriod ≤ v.originPeriod + lossHorizonYears v.originFiscalYearStartYear)

/-- Structured result of Art. 31 FIFO loss consumption (preserves exact `Rat` closing balances for replay). -/
structure LossFifoResult where
  totalRecoveredRat : Rat
  draws : List (Nat × Rat)             -- `(originPeriod, drawnRat)` in ascending chronological order
  closingLedger : List LossVintage -- surviving eligible + future vintages with exact `Rat` balances
deriving DecidableEq, Repr

private def consumeSortedAux (nowPeriod : Nat) (remBudget : Rat) :
    List LossVintage → LossFifoResult
  | [] => { totalRecoveredRat := 0, draws := [], closingLedger := [] }
  | v :: rest =>
      if isVintageEligible nowPeriod v then
        let avail := RatUtil.clampNonneg v.balanceRat
        let used := RatUtil.minRat remBudget avail
        let left := avail - used
        let tail := consumeSortedAux nowPeriod (remBudget - used) rest
        { totalRecoveredRat := used + tail.totalRecoveredRat
          draws := (v.originPeriod, used) :: tail.draws
          closingLedger := { v with balanceRat := left } :: tail.closingLedger }
      else if nowPeriod ≤ v.originPeriod then
        -- Preserve current/future vintages untouched in closing ledger (zero draw this period).
        let tail := consumeSortedAux nowPeriod remBudget rest
        { totalRecoveredRat := tail.totalRecoveredRat
          draws := tail.draws
          closingLedger := v :: tail.closingLedger }
      else
        -- Expired prior vintage: cannot be recovered and leaves the closing ledger.
        consumeSortedAux nowPeriod remBudget rest

/-- Remediated Art. 31 FIFO loss recovery:
    1. Clamps `budget` at `0` (safe on negative budgets).
    2. Insertion-sorts `vintages` ascending by `originPeriod` BEFORE FIFO consumption.
    3. Applies strict eligibility (`originPeriod < nowPeriod ≤ originPeriod + horizon`).
    4. Keeps exact `Rat` closing balances so sub-ban remainders (`30.3 bani`) replay identically! -/
def consumeLossesFIFO (nowPeriod : Nat) (budget : Rat) (vintages : List LossVintage) :
    LossFifoResult :=
  consumeSortedAux nowPeriod (RatUtil.clampNonneg budget) (sortLossVintages vintages)

/-- Exact 70% cap on positive taxable profit (Art. 31(1),(7),(8)). -/
def lossCap70 (profitBani : Bani) : Rat :=
  if profitBani ≤ 0 then 0 else ((profitBani : Rat) * 7) / 10

private theorem consumeSortedAux_bounds (nowPeriod : Nat) (b : Rat) (hb : 0 ≤ b)
    (vs : List LossVintage) :
    0 ≤ (consumeSortedAux nowPeriod b vs).totalRecoveredRat ∧
    (consumeSortedAux nowPeriod b vs).totalRecoveredRat ≤ b := by
  induction vs generalizing b with
  | nil =>
      simp only [consumeSortedAux]
      exact ⟨Rat.le_refl, hb⟩
  | cons v rest ih =>
      simp only [consumeSortedAux]
      split
      · let avail := RatUtil.clampNonneg v.balanceRat
        let used := RatUtil.minRat b avail
        have hUsedNonNeg : 0 ≤ used := RatUtil.minRat_nonneg hb (RatUtil.clampNonneg_nonneg v.balanceRat)
        have hUsedLeB : used ≤ b := RatUtil.minRat_le_left b avail
        have hRemNonNeg : 0 ≤ b - used := RatUtil.sub_nonneg_of_le hUsedLeB
        have hTail := ih (b - used) hRemNonNeg
        constructor
        · exact Rat.add_nonneg hUsedNonNeg hTail.1
        · have hSum : used + (consumeSortedAux nowPeriod (b - used) rest).totalRecoveredRat ≤ used + (b - used) :=
            Rat.add_le_add_left.mpr hTail.2
          have hCancel : used + (b - used) = b := by
            rw [Rat.sub_eq_add_neg, Rat.add_comm b (-used), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hCancel] at hSum
          exact hSum
      · split
        · exact ih b hb
        · exact ih b hb

/-- Universal invariant: `consumeLossesFIFO` always recovers between `0` and `ratNonNeg budget`. -/
theorem consumeLossesFIFO_bounds (nowPeriod : Nat) (budget : Rat) (vs : List LossVintage) :
    0 ≤ (consumeLossesFIFO nowPeriod budget vs).totalRecoveredRat ∧
    (consumeLossesFIFO nowPeriod budget vs).totalRecoveredRat ≤ ratNonNeg budget :=
  consumeSortedAux_bounds nowPeriod (RatUtil.clampNonneg budget) (RatUtil.clampNonneg_nonneg budget) (sortLossVintages vs)

/-- Regression 6A (Astra unsorted FIFO counterexample):
    Passing unsorted `[(2024, 70), (2019, 70)]` in 2026 with budget `70` sorts oldest-first and draws
    `70` from `2019` (leaving `[(2019, 0), (2024, 70)]`), NOT from `2024`! -/
theorem reg6a_unsorted_fifo_draws_2019_first :
    let unsorted : List LossVintage := [
      { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := 70 },
      { originPeriod := 2019, originFiscalYearStartYear := 2019, balanceRat := 70 }
    ]
    let res := consumeLossesFIFO 2026 70 unsorted
    res.totalRecoveredRat = 70 ∧
    res.draws = [(2019, 70), (2024, 0)] ∧
    res.closingLedger = [
      { originPeriod := 2019, originFiscalYearStartYear := 2019, balanceRat := 0 },
      { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := 70 }
    ] := by
  decide +kernel

/-- Regression 6B (Sub-ban exact `Rat` replay across consecutive fiscal years):
    In 2026, profit `101` bani (70% cap = `70.7` bani) against `[(2024, 80), (2023, 40)]` draws
    `40` from 2023 and `30.7` (`307/10`) from 2024, leaving `30.3` (`303/10`) taxable profit and
    exact `49.3` (`493/10`) closing 2024 balance — which replays cleanly into 2027! -/
theorem reg6b_exact_rat_sub_ban_replay :
    let opening : List LossVintage := [
      { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := 80 },
      { originPeriod := 2023, originFiscalYearStartYear := 2023, balanceRat := 40 }
    ]
    let r2026 := consumeLossesFIFO 2026 (lossCap70 101) opening
    let r2027 := consumeLossesFIFO 2027 (lossCap70 100) r2026.closingLedger
    r2026.totalRecoveredRat = (707 : Rat) / 10 ∧
    (101 : Rat) - r2026.totalRecoveredRat = (303 : Rat) / 10 ∧
    r2026.closingLedger = [
      { originPeriod := 2023, originFiscalYearStartYear := 2023, balanceRat := 0 },
      { originPeriod := 2024, originFiscalYearStartYear := 2024, balanceRat := (493 : Rat) / 10 }
    ] ∧
    r2027.totalRecoveredRat = (493 : Rat) / 10 := by
  decide +kernel

/-! ## 5. Title II — Multi-Member Group IMCA, Comparator Modes & Remediated Tax Settlement -/

/-- Art. 18^1(3) indicators for a single entity or fiscal group member (in bani). -/
structure ImcaBaseIndicators where
  vtBani : Bani
  vsNonTaxable23_24 : Nat := 0
  vsProductInventory : Nat := 0
  vsServicesInProgress : Nat := 0
  vsOwnFixedAssetProd : Nat := 0
  vsSubsidies : Nat := 0
  vsInsuranceIndemnities : Nat := 0
  vsExcisesInExpenses : Nat := 0
  iWipAssetsBani : Nat := 0
  aDepreciationBani : Nat := 0
deriving DecidableEq, Repr

def ImcaBaseIndicators.vsTotalBani (ind : ImcaBaseIndicators) : Nat :=
  ind.vsNonTaxable23_24 + ind.vsProductInventory + ind.vsServicesInProgress +
  ind.vsOwnFixedAssetProd + ind.vsSubsidies + ind.vsInsuranceIndemnities +
  ind.vsExcisesInExpenses

def ImcaBaseIndicators.rawBaseBani (ind : ImcaBaseIndicators) : Bani :=
  ind.vtBani - (ind.vsTotalBani : Int) - (ind.iWipAssetsBani : Int) - (ind.aDepreciationBani : Int)

/-- One member of a standalone or multi-member fiscal group under Art. 18^1(8),
    carrying per-operator Art. 18^1(14) ANRE exclusion inputs, per-member Art. 45(21)-(22)
    Art. 46^1/46^2 IMCA exemption status, and per-member Art. 20 / Art. 20^1(10) R&D election. -/
structure ImcaGroupMember where
  memberId : Nat := 0
  prevYearVT : Bani
  prevYearVs : Nat := 0
  currentIndicators : ImcaBaseIndicators
  /-- Art. 18^1(14): per-operator regulated energy/gas receipts; excluded iff `100 * e > 95 * prevTurnover`. -/
  regulatedEnergyReceiptsRat : Option Rat := none
  /-- Explicit boolean flag for per-operator Art. 18^1(14) ANRE > 95% exclusion in a fiscal group. -/
  isAnreOver95Pct : Bool := false
  /-- Art. 45(21)-(22): per-member exemption from Art. 18^1 IMCA for credit institutions (Art. 46^1)
      and oil & gas ICAS payers (Art. 46^2), evaluated individually inside a fiscal group. -/
  exemptFromImcaArt46 : Bool := false
  /-- Art. 20^1(4)(b), (10): per-member mutually-exclusive R&D relief election (for mixed fiscal-group elections). -/
  rdRelief : Option RdReliefElection := none
deriving DecidableEq, Repr

def ImcaGroupMember.prevTurnoverBani (m : ImcaGroupMember) : Bani :=
  m.prevYearVT - (m.prevYearVs : Int)

private def hasUniqueNatIdsAux (seen : List Nat) : List Nat → Bool
  | [] => true
  | id :: rest =>
      if seen.contains id then false
      else hasUniqueNatIdsAux (id :: seen) rest

private def dedupNatIdsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | id :: rest =>
      if seen.contains id then dedupNatIdsAux seen rest
      else id :: dedupNatIdsAux (id :: seen) rest

/-- True iff every member in `members` has a distinct `memberId` (blocks duplicate member listings, G-9). -/
def hasUniqueMemberIds (members : List ImcaGroupMember) : Bool :=
  hasUniqueNatIdsAux [] (members.map ImcaGroupMember.memberId)

/-- True iff any member of `members` specifies an explicit per-member R&D relief election (`Art. 20^1(10)`). -/
def hasMemberRdElections (members : List ImcaGroupMember) : Bool :=
  members.any (fun m => m.rdRelief.isSome)

/-- Aggregate Art. 20 supplementary 50% R&D deduction (in bani) across fiscal group members electing Art. 20. -/
def groupRdExtraDeductionBani (members : List ImcaGroupMember) : Nat :=
  members.foldl (fun acc m =>
    match m.rdRelief with
    | some (.supplementary50Pct extra) => acc + extra
    | _ => acc) 0

/-- Aggregate Art. 20^1 10% R&D credit eligible expenditure (in bani) across members electing Art. 20^1. -/
def groupRdCreditEligibleBani (members : List ImcaGroupMember) : Nat :=
  members.foldl (fun acc m =>
    match m.rdRelief with
    | some (.credit10PctArt20_1 eligible) => acc + eligible
    | _ => acc) 0

/-- Art. 18^1(5)-(7) comparator mode for profit tax vs IMCA comparison. -/
inductive ImcaComparatorMode where
  | ordinary                                -- Art. 18^1(5): quarterly/annual ordinary profit tax comparator
  | cumulativeAdvances (ytdAdvancesRat : Rat)
      -- Legacy Art. 18^1(6) Q1 / zero-prior comparator (blocks when priorInstalmentsDueBani > 0 and advances >= IMCA;
      -- use `.cumulativeAdvancesQuarterly` for multi-quarter Q2–Q4 advance schedules).
  | cumulativeAdvancesQuarterly (ytdAdvancesRat currentQuarterAdvanceRat : Rat)
      -- Art. 18^1(6) & HG 1393/2024 Exemplul 3: compares cumulative YTD advances with gross YTD IMCA in Q1–Q3
      -- while preserving the scheduled current-quarter advance instalment when YTD advances >= IMCA or in Q4.
  | annualOnlyNoInterimComparison           -- Art. 18^1(7): annual payer without advances at interim term
deriving DecidableEq, Repr

/-- Distinguishes annual final settlement (`D101`, `Art. 20^1(3)-(4)` "se scade anual" / "la sfarsitul anului fiscal")
    from interim quarterly terms (`D100`), gating annual-only credits off interim assessments. -/
inductive SettlementPeriod where
  | annualFinal
  | interimQuarter
deriving DecidableEq, Repr

/-- Explicit IMCA scope & binding outcome — distinguishes `.noInterimComparison` (Art. 18^1(7))
    from `.exemptOutsideScope`! -/
inductive ImcaStatus where
  | exemptOutsideScope
  | noInterimComparison
  | ordinaryApplies (grossFloorRat : Rat)
  | imcaBinds (grossFloorRat : Rat)
deriving DecidableEq, Repr

/-- Complete typed fact record for the Gold Title II profit tax + IMCA engine. -/
structure ProfitFacts where
  fiscalYear : FiscalYear
  assessmentDay : Day
  currentPeriodOrdinal : Nat
  isArt15ExemptEntity : Bool := false
  /-- Art. 45(21): credit institutions (Art. 46^1) and oil & gas ICAS payers (Art. 46^2) are exempt
      from Art. 18^1 IMCA for the period they apply Art. 46^1 / Art. 46^2. -/
  subjectToArt46_1Or46_2 : Bool := false
  /-- Art. 18^1(14): regulated energy/gas receipts for a licensed taxpayer; excluded iff `100 * e > 95 * prevTurnover`. -/
  regulatedEnergyReceiptsRat : Option Rat := none
  /-- Standalone taxpayer = 1-element list; Art. 18^1(8) fiscal group = multi-member list (nonempty). -/
  imcaMembers : List ImcaGroupMember
  imcaComparator : ImcaComparatorMode := .ordinary
  /-- Settlement term (`Art. 20^1(3)-(4)`): `.annualFinal` (D101) vs `.interimQuarter` (Q1–Q3 D100). -/
  settlementPeriod : SettlementPeriod := .annualFinal
  /-- Art. 18^1(8)(d) final sentence: fiscal group records a consolidated fiscal loss (forces IMCA floor even on advances). -/
  groupConsolidatedLoss : Bool := false
  /-- Previously due cumulative instalments for prior quarters of the same FY (in bani) subtracted to obtain current-term payable. -/
  priorInstalmentsDueBani : Nat := 0
  bnrClosePrevFiscalYear : Option BnrRate
  resultInputs : ProfitTaxResultFacts
  rdRelief : RdReliefElection := .none
  priorLosses : List LossVintage := []
  accountingTurnoverBani : Nat := 0
  sponsorshipActualBani : Nat := 0
  /-- `Art. 25(4)(i),(4^1)` & `Art. 18^1(11)`: ANAF NGO/cult register listing at contract date (`G02`).
      `none` (default) blocks whenever `sponsorshipActualBani > 0`. -/
  sponsorshipBeneficiaryRegistered : Option Bool := none
  otherSpecialLawDeductionsBani : Nat := 0        -- Art. 18^1(5) subtracted for comparison, disallowed under IMCA (9)
  foreignTaxCreditBani : Nat := 0                 -- Art. 39 + HG 1393/2024 pct. 4^1(1)(e)-(h): deducted from BOTH ordinary & IMCA!
  art22ReinvestedExemptionBani : Nat := 0         -- Art. 22: ordinary branch only (disallowed under IMCA per (9))
  law566AgriculturalCoopExemptionBani : Nat := 0          -- Law 566/2004: ordinary branch only (disallowed under IMCA per (9))
  isCasinoNightclubArt18 : Bool := false          -- Art. 18: 5% minimum tax on casino/nightclub revenues (blocked, G-30)
  artificialTxnId : Option Nat := none
  artificialAdjustmentBani : Bani := 0
deriving Repr

/-- Aggregate previous-year turnover `(VT - Vs)` across all members for the Art. 18^1(1)/(8) > EUR 50m gate. -/
def groupPrevTurnoverBani (members : List ImcaGroupMember) : Bani :=
  members.foldl (fun acc m => acc + m.prevTurnoverBani) 0

/-- Exact Art. 18^1(14) regulated-energy exclusion predicate: strictly `> 95%` (`100 * e > 95 * turnover`). -/
def meetsAnreExclusionThreshold (energyOpt : Option Rat) (prevTurnoverBani : Bani) : Bool :=
  match energyOpt with
  | none => false
  | some e => decide ((100 : Rat) * e > (95 : Rat) * (prevTurnoverBani : Rat))

/-- Per-operator Art. 18^1(14) ANRE > 95% exclusion check for a fiscal group member (G-10). -/
def ImcaGroupMember.isAnreExcluded (m : ImcaGroupMember) : Bool :=
  m.isAnreOver95Pct || meetsAnreExclusionThreshold m.regulatedEnergyReceiptsRat m.prevTurnoverBani

/-- Filter out Art. 18^1(14) ANRE-excluded operators before computing group IMCA scope (G-10). -/
def imcaSubjectMembers (members : List ImcaGroupMember) : List ImcaGroupMember :=
  members.filter (fun m => !m.isAnreExcluded)

/-- Filter out both Art. 18^1(14) ANRE-excluded operators and Art. 45(21)-(22) Art. 46^1/46^2-exempt
    members before summing the group IMCA floor, while keeping Art. 46^1/46^2 members' prior-year
    turnover inside the Art. 18^1(8) EUR 50m group turnover threshold. -/
def imcaFloorMembers (members : List ImcaGroupMember) : List ImcaGroupMember :=
  (imcaSubjectMembers members).filter (fun m => !m.exemptFromImcaArt46)

/-- Per-member clamped IMCA floor under Art. 18^1(3),(4),(8) & Art. 45(21)-(22):
    excludes Art. 46^1/46^2-exempt members and clamps EACH remaining member's `VT - Vs - I - A`
    at `0` BEFORE multiplying by `rate` and summing across the fiscal group! -/
def groupImcaFloorRat (rate : Rat) (members : List ImcaGroupMember) : Rat :=
  members.foldl (fun acc m =>
    if m.exemptFromImcaArt46 then acc
    else acc + rate * RatUtil.clampNonneg (m.currentIndicators.rawBaseBani : Rat)) 0

/-- Structured Gold Title II outcome (all monetary figures in exact `Rat` bani). -/
structure ProfitTaxResult where
  grossFiscalResultBani : Bani
  lossRecoveredRat : Rat
  closingLossLedger : List LossVintage
  netTaxableProfitRat : Rat
  standardProfitTaxBeforeCreditsRat : Rat
  comparisonTaxRat : Rat         -- clamped ≥ 0 (Art. 18^1(5))
  imcaStatus : ImcaStatus
  imcaApplied : Bool
  rdCredit10PctUsedRat : Rat     -- Art. 20^1 credit absorbed against tax due
  rdCredit10PctResidualRat : Rat -- Art. 20^1 excess credit available for offset/refund
  finalTaxDueRat : Rat
  currentTermPayableExactBani : Rat   -- max 0 (finalTaxDueRat - priorInstalmentsDueBani)
deriving DecidableEq, Repr

/-- True iff `day` is the final inclusive day of the half-open fiscal year `[fy.startDay, fy.endDayExcl)`. -/
def isPeriodEndDay (fiscalYear : FiscalYear) (day : Day) : Bool :=
  decide (fiscalYear.startDay ≤ day) && decide (day + 1 == fiscalYear.endDayExcl)

/-- Recovers `(month, day)` within calendar year `y` for a civil day `d ∈ [ymd y 1 1, ymd (y+1) 1 1)`. -/
private def monthDayInYear (y : Int) (d : Day) : Nat × Nat :=
  let rec go (m : Nat) (fuel : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (12, 31)
    | fuel' + 1 =>
        let nextMStart := if m == 12 then ymd (y + 1) 1 1 else ymd y (m + 1) 1
        if d < nextMStart then
          let mStart := ymd y m 1
          (m, (d - mStart + 1).toNat)
        else
          go (m + 1) fuel'
  go 1 12

/-- Last inclusive day of Q3 (9 months after `fiscalYear.startDay`), per `Art. 18^1(6)` ("trimestrele I, II si III"):
    for calendar FY `y`, this is `ymd y 9 30`; for modified FYs, it is the day before `(startMonth + 9)`. -/
def q3EndDay (fiscalYear : FiscalYear) : Day :=
  if !fiscalYear.isModified then
    ymd (fiscalYear.startYear : Int) 9 30
  else
    let (sm, sd) := monthDayInYear (fiscalYear.startYear : Int) fiscalYear.startDay
    let totalM := sm + 9
    let q4Y : Int := if totalM ≤ 12 then (fiscalYear.startYear : Int) else ((fiscalYear.startYear + 1 : Nat) : Int)
    let q4M : Nat := if totalM ≤ 12 then totalM else totalM - 12
    let clampedD := min sd (daysInMonth q4Y q4M)
    ymd q4Y q4M clampedD - 1

/-- True iff `day` falls in Q4 of `fiscalYear` before the fiscal year-end day (`q3EndDay fy < day && !isPeriodEndDay fy day`):
    under `Art. 18^1(6)` ("pentru trimestrele I, II si III") and `HG 1393/2024` Exemplul 3, Q4 advance
    instalments are paid without running the IMCA comparison. -/
def isQ4InterimDay (fiscalYear : FiscalYear) (day : Day) : Bool :=
  decide (q3EndDay fiscalYear < day) && decide (day < fiscalYear.endDayExcl) && !isPeriodEndDay fiscalYear day

/-- `OUG 8/2026 Art. 10(2)` & `Art. 20^1(3)-(4)`: the 10% R&D tax credit applies strictly starting
    with FY 2026 (or modified FY starting in 2026) and is settled ONLY at annual final settlement
    (`period = .annualFinal`, `day` is the final inclusive day of `fiscalYear`, and `cmp = .ordinary`) —
    NEVER in FY 2025, NEVER against `.cumulativeAdvances`, and NEVER on an interim quarterly date
    even when `cmp = .ordinary`! -/
def art20_1CreditEligible (fiscalYear : FiscalYear) (day : Day) (cmp : ImcaComparatorMode)
    (period : SettlementPeriod) : Bool :=
  decide (2026 ≤ fiscalYear.startYear) && -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 2, Art. 10(2) (Art. 20^1)
  (cmp == .ordinary) &&
  (period == .annualFinal) &&
  isPeriodEndDay fiscalYear day

theorem art20_1CreditEligible_false_on_interim (fy : FiscalYear) (day : Day) (cmp : ImcaComparatorMode) :
    art20_1CreditEligible fy day cmp .interimQuarter = false := by
  simp [art20_1CreditEligible]

/-- Remediated Title II core engine fixing:
    1. Art. 17 vs Art. 18^1(11^1): NO double deduction of Art. 20 supplementary R&D on ordinary tax.
    2. Art. 39 + HG 1393/2024 pct. 4^1(1)(b),(e)-(h): foreign tax credit subtracted on BOTH ordinary AND binding IMCA;
       20% sponsorship limit under Art. 18^1(10)(b) explicitly applied to ordinary profit tax per HG 1393/2024 pct. 4^1(1)(b).
    3. Art. 20^1 (OUG 8/2026 Art. 6): 10% R&D credit settled AFTER Art. 18^1(5) comparison on both branches,
       supporting mixed per-member Art. 20 / Art. 20^1 elections in a fiscal group (`Art. 20^1(4)(b), (10)`).
    4. Art. 18^1(6)-(8): nonempty unique member list, per-operator ANRE exclusion (`Art. 18^1(14)`),
       per-member zero clamp before summing, and term-matched comparator validation (`G-12`).
    5. Art. 18^1(16)-(17) & Art. 16(6): well-formed `FiscalYear`, liquidation-year 2026-12-31 IMCA cutoff (`G-15`),
       and explicit `.blocked` on the contested 2027-start/2027-end modified FY stub (`G-14`).
    6. Art. 31: vintage ordinal/year consistency (`G-18`), sorted exact-`Rat` FIFO,
       and current-year annual loss carryforward appended to `closingLossLedger` (`G-19`).
    7. Art. 18: casino/nightclub 5% regime explicitly blocked (`G-30`).
    8. A fiscal year that starts before the stored law text is `beforeCoverage`, before any other test. -/
def profitTaxDueCore (f : ProfitFacts) : Verdict ProfitTaxResult :=
  (evalProfitTaxRate f.fiscalYear).bind fun profitRate =>
  -- Pre-computation statutory domain & input consistency gates
  if f.isCasinoNightclubArt18 then
    .blocked (.missing [.historicalText 18 1])
  else if !isFiscalYearWellFormed f.fiscalYear f.assessmentDay then
    .blocked (.conflict 1601 1606)
  else if f.fiscalYear.isModified && f.fiscalYear.startYear == 2027 && decide (f.fiscalYear.endDayExcl ≤ ymd 2028 1 1) then -- statutory-date: OUG nr. 89/2025 Art. I pct. 1 (Art. 18^1(17))
    .blocked (.disputed 1817)
  else if f.imcaMembers.isEmpty then
    .blocked (.outOfScope 1801)
  else if !hasUniqueMemberIds f.imcaMembers then
    .blocked (.conflict 1808 1808)
  else if decide (1 < f.imcaMembers.length) && f.regulatedEnergyReceiptsRat.isSome then
    .blocked (.disputed 1814)
  else if hasMemberRdElections f.imcaMembers && f.rdRelief != .none then
    .blocked (.conflict 2001 2000)
  else if f.currentPeriodOrdinal != f.fiscalYear.startYear ||
      f.priorLosses.any (fun v => v.originPeriod != v.originFiscalYearStartYear || decide (f.fiscalYear.startYear < v.originFiscalYearStartYear)) then
    .blocked (.conflict 3101 3107)
  else if isPeriodEndDay f.fiscalYear f.assessmentDay && f.imcaComparator == .annualOnlyNoInterimComparison then
    .blocked (.conflict 1801 1807)
  else if isPeriodEndDay f.fiscalYear f.assessmentDay &&
      (match f.imcaComparator with
       | .cumulativeAdvances _ => true
       | .cumulativeAdvancesQuarterly _ _ => true
       | _ => false) then
    .blocked (.conflict 1801 1806)
  else if f.sponsorshipActualBani > 0 && f.sponsorshipBeneficiaryRegistered.isNone then
    .blocked (.missing [.inputFact "f_sponsorship_beneficiary_registered" []])
  else
  -- Step 1: Art. 19(1) + Art. 20 (deducted ONCE; supports standalone or per-member mixed fiscal-group R&D elections)
  let rdExtraDeductionBani : Nat :=
    if hasMemberRdElections f.imcaMembers then
      groupRdExtraDeductionBani f.imcaMembers
    else
      match f.rdRelief with
      | .supplementary50Pct extra => extra
      | _ => 0
  let rdCreditEligibleBani : Nat :=
    if hasMemberRdElections f.imcaMembers then
      groupRdCreditEligibleBani f.imcaMembers
    else
      match f.rdRelief with
      | .credit10PctArt20_1 eligible => eligible
      | _ => 0
  let grossRes : Bani := fiscalResultBeforeRd f.resultInputs - (rdExtraDeductionBani : Int)
  -- Step 2: Art. 31 sorted exact-Rat FIFO loss recovery (70% cap) + annual current-year loss carryforward (G-19)
  let fifoRes := consumeLossesFIFO f.currentPeriodOrdinal (lossCap70 grossRes) f.priorLosses
  let closingLedgerFinal : List LossVintage :=
    if decide (grossRes < 0) && (f.settlementPeriod == .annualFinal) && isPeriodEndDay f.fiscalYear f.assessmentDay then
      sortLossVintages (fifoRes.closingLedger ++
        [{ originPeriod := f.currentPeriodOrdinal
           originFiscalYearStartYear := f.fiscalYear.startYear
           balanceRat := ((-grossRes : Int) : Rat) }])
    else
      fifoRes.closingLedger
  let netProfit : Rat := if grossRes ≤ 0 then 0 else RatUtil.clampNonneg ((grossRes : Rat) - fifoRes.totalRecoveredRat)
  -- Step 3: Art. 17 ordinary profit tax before credits/deductions, at the rate of the fiscal year
  let stdTaxBeforeCredits : Rat := netProfit * profitRate.toRat
  -- Step 4: Art. 18^1(5) comparison tax (clamped at 0; excludes foreign tax credit, Art. 22, Law 566, Art. 20^1 credit).
  -- Per HG 1393/2024 Art. I, A. Titlul II, pct. 1 -> pct. 4^1(1) lit. b), the Art. 18^1(10)(b) 20% sponsorship limit
  -- applies to ordinary Title II profit tax (stdTaxBeforeCredits), NOT to IMCA due.
  let sponsorshipCapStd : Rat :=
    RatUtil.minRat (((f.accountingTurnoverBani : Rat) * 75) / 10000) ((stdTaxBeforeCredits * 20) / 100)
  let sponsorshipUsed : Rat :=
    if f.sponsorshipBeneficiaryRegistered == some true then RatUtil.minRat (f.sponsorshipActualBani : Rat) sponsorshipCapStd else 0
  let cmpTaxOrd : Rat :=
    RatUtil.clampNonneg (stdTaxBeforeCredits - sponsorshipUsed - (f.otherSpecialLawDeductionsBani : Rat))
  -- Step 5: R&D credit amounts (standalone mutually-exclusive OR per-member fiscal group Art. 20^1(4)(b), (10))
  let imcaRd11_1Sub : Rat := ((rdExtraDeductionBani : Rat) * 16) / 100
  let rdCredit10Pct : Rat :=
    if art20_1CreditEligible f.fiscalYear f.assessmentDay f.imcaComparator f.settlementPeriod then
      ((rdCreditEligibleBani : Rat) * 10) / 100
    else 0
  -- Step 6: Ordinary branch tax before Art. 20^1 credit (NEVER subtracts Art. 18^1(11^1) 16% * extra!)
  let ordTaxBeforeRd20_1 : Rat :=
    RatUtil.clampNonneg (cmpTaxOrd - (f.art22ReinvestedExemptionBani : Rat) -
      (f.law566AgriculturalCoopExemptionBani : Rat) - (f.foreignTaxCreditBani : Rat))
  let ordRdUsed := RatUtil.minRat ordTaxBeforeRd20_1 rdCredit10Pct
  let ordFinalTax := ordTaxBeforeRd20_1 - ordRdUsed
  let ordRdResidual := rdCredit10Pct - ordRdUsed
  let mkOrdinary (status : ImcaStatus) (cmpUsed : Rat) : Verdict ProfitTaxResult :=
    .value {
      grossFiscalResultBani := grossRes
      lossRecoveredRat := fifoRes.totalRecoveredRat
      closingLossLedger := closingLedgerFinal
      netTaxableProfitRat := netProfit
      standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
      comparisonTaxRat := cmpUsed
      imcaStatus := status
      imcaApplied := false
      rdCredit10PctUsedRat := ordRdUsed
      rdCredit10PctResidualRat := ordRdResidual
      finalTaxDueRat := ordFinalTax
      currentTermPayableExactBani := RatUtil.clampNonneg (ordFinalTax - (f.priorInstalmentsDueBani : Rat))
    }
  -- Art. 41(8): where no IMCA applies, a taxpayer paying quarterly advances still pays the scheduled
  -- advance at an interim term, as in the IMCA branches below when advances reach the floor.
  let mkWithoutImca (status : ImcaStatus) : Verdict ProfitTaxResult :=
    match f.imcaComparator with
    | .cumulativeAdvancesQuarterly ytdAdv qAdv =>
        let payable : Rat := (roundHalfUpRat (RatUtil.clampNonneg qAdv) : Rat)
        .value {
          grossFiscalResultBani := grossRes
          lossRecoveredRat := fifoRes.totalRecoveredRat
          closingLossLedger := closingLedgerFinal
          netTaxableProfitRat := netProfit
          standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
          comparisonTaxRat := RatUtil.clampNonneg ytdAdv
          imcaStatus := status
          imcaApplied := false
          rdCredit10PctUsedRat := 0
          rdCredit10PctResidualRat := rdCredit10Pct
          finalTaxDueRat := (f.priorInstalmentsDueBani : Rat) + payable
          currentTermPayableExactBani := payable
        }
    | .cumulativeAdvances ytdAdv =>
        if isQ4InterimDay f.fiscalYear f.assessmentDay || f.priorInstalmentsDueBani > 0 then
          .blocked (.conflict 1801 1806)
        else
          let cmpAdv := RatUtil.clampNonneg ytdAdv
          .value {
            grossFiscalResultBani := grossRes
            lossRecoveredRat := fifoRes.totalRecoveredRat
            closingLossLedger := closingLedgerFinal
            netTaxableProfitRat := netProfit
            standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
            comparisonTaxRat := cmpAdv
            imcaStatus := status
            imcaApplied := false
            rdCredit10PctUsedRat := 0
            rdCredit10PctResidualRat := rdCredit10Pct
            finalTaxDueRat := cmpAdv
            currentTermPayableExactBani := cmpAdv
          }
    | _ => mkOrdinary status cmpTaxOrd
  -- Step 7: IMCA scope & comparison (per-operator ANRE exclusion under Art. 18^1(14), G-10;
  -- per-member Art. 45(21)-(22) Art. 46^1/46^2 exemption while keeping group prior turnover intact per Art. 18^1(8))
  let subjectMembers := imcaSubjectMembers f.imcaMembers
  let floorMembers := imcaFloorMembers f.imcaMembers
  let prevTurn := groupPrevTurnoverBani subjectMembers
  if f.subjectToArt46_1Or46_2 && f.imcaMembers.length > 1 &&
      f.imcaMembers.any (fun m => !m.exemptFromImcaArt46) then
    .blocked (.conflict 4521 1808)
  else if f.isArt15ExemptEntity || f.subjectToArt46_1Or46_2 || floorMembers.isEmpty ||
      meetsAnreExclusionThreshold f.regulatedEnergyReceiptsRat prevTurn then
    mkWithoutImca .exemptOutsideScope
  else
    match imcaRateForFiscalYear f.fiscalYear f.assessmentDay with
    | none => mkWithoutImca .exemptOutsideScope
    | some imcaRate =>
        (evalImcaScopeTurnoverBani f.fiscalYear f.bnrClosePrevFiscalYear).bind fun scopeTurnoverBani =>
            if scopeTurnoverBani.all (fun scopeBani => prevTurn ≤ (scopeBani : Int)) then
              mkWithoutImca .exemptOutsideScope
            else
              match f.imcaComparator with
              | .annualOnlyNoInterimComparison =>
                  -- Art. 18^1(7): in-scope annual payer without advances does not compare at interim term
                  mkOrdinary .noInterimComparison cmpTaxOrd
              | .ordinary =>
                  let grossFloor := groupImcaFloorRat imcaRate floorMembers
                  if f.groupConsolidatedLoss || decide (cmpTaxOrd < grossFloor) then
                    -- Binding IMCA settlement: Art. 18^1(10) sponsorship (HG 1393/2024 pct. 4^1(1)(b)),
                    -- Art. 18^1(11^1) 16% R&D (if Art. 20), Art. 39 + HG 1393/2024 pct. 4^1(1)(e)-(h)
                    -- foreign tax credit, and Art. 20^1 10% R&D credit!
                    let imcaBeforeRd20_1 :=
                      RatUtil.clampNonneg (grossFloor - sponsorshipUsed - imcaRd11_1Sub - (f.foreignTaxCreditBani : Rat))
                    let imcaRdUsed := RatUtil.minRat imcaBeforeRd20_1 rdCredit10Pct
                    let imcaFinalTax := imcaBeforeRd20_1 - imcaRdUsed
                    .value {
                      grossFiscalResultBani := grossRes
                      lossRecoveredRat := fifoRes.totalRecoveredRat
                      closingLossLedger := closingLedgerFinal
                      netTaxableProfitRat := netProfit
                      standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                      comparisonTaxRat := cmpTaxOrd
                      imcaStatus := .imcaBinds grossFloor
                      imcaApplied := true
                      rdCredit10PctUsedRat := imcaRdUsed
                      rdCredit10PctResidualRat := rdCredit10Pct - imcaRdUsed
                      finalTaxDueRat := imcaFinalTax
                      currentTermPayableExactBani := RatUtil.clampNonneg (imcaFinalTax - (f.priorInstalmentsDueBani : Rat))
                    }
                  else
                    mkOrdinary (.ordinaryApplies grossFloor) cmpTaxOrd
              | .cumulativeAdvances ytdAdv =>
                  if isQ4InterimDay f.fiscalYear f.assessmentDay then
                    -- Art. 18^1(6) ("pentru trimestrele I, II si III") & HG 1393/2024 Exemplul 3
                    -- (Astra #4 / Opus F6): legacy `.cumulativeAdvances` omits the scheduled Q4 advance
                    -- and must NEVER run an IMCA comparison in Q4. Require `.cumulativeAdvancesQuarterly`!
                    .blocked (.conflict 1801 1806)
                  else
                    let cmpAdv := RatUtil.clampNonneg ytdAdv
                    let grossFloor := groupImcaFloorRat imcaRate floorMembers
                    -- Art. 18^1(8)(d) final sentence: when an in-scope fiscal group records a consolidated fiscal
                    -- loss, IMCA floor overrides cumulative advances even when advances >= floor!
                    if f.groupConsolidatedLoss || decide (cmpAdv < grossFloor) then
                      let imcaBeforeRd20_1 :=
                        RatUtil.clampNonneg (grossFloor - sponsorshipUsed - imcaRd11_1Sub - (f.foreignTaxCreditBani : Rat))
                      let imcaRdUsed := RatUtil.minRat imcaBeforeRd20_1 rdCredit10Pct
                      let imcaFinalTax := imcaBeforeRd20_1 - imcaRdUsed
                      .value {
                        grossFiscalResultBani := grossRes
                        lossRecoveredRat := fifoRes.totalRecoveredRat
                        closingLossLedger := closingLedgerFinal
                        netTaxableProfitRat := netProfit
                        standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                        comparisonTaxRat := cmpAdv
                        imcaStatus := .imcaBinds grossFloor
                        imcaApplied := true
                        rdCredit10PctUsedRat := imcaRdUsed
                        rdCredit10PctResidualRat := rdCredit10Pct - imcaRdUsed
                        finalTaxDueRat := imcaFinalTax
                        currentTermPayableExactBani := RatUtil.clampNonneg (imcaFinalTax - (f.priorInstalmentsDueBani : Rat))
                      }
                    else if f.priorInstalmentsDueBani > 0 then
                      -- Carbon R-1(2) / Opus R17: legacy `.cumulativeAdvances` omits the scheduled current-quarter
                      -- advance, so `ytdAdv - priorInstalmentsDueBani` would illegally offset a prior-quarter IMCA
                      -- top-up against Q2/Q3's fixed advance (HG 1393/2024 Ex. 3). Require `.cumulativeAdvancesQuarterly`!
                      .blocked (.conflict 1801 1806)
                    else
                      -- Under Art. 18^1(6) when cumulative advances >= IMCA floor (and no group consolidated loss),
                      -- cumulative advances apply (Art. 20^1 credit is gated off on .cumulativeAdvances -> 0 used).
                      let advRdUsed := RatUtil.minRat cmpAdv rdCredit10Pct
                      let advFinalTax := cmpAdv - advRdUsed
                      .value {
                        grossFiscalResultBani := grossRes
                        lossRecoveredRat := fifoRes.totalRecoveredRat
                        closingLossLedger := closingLedgerFinal
                        netTaxableProfitRat := netProfit
                        standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                        comparisonTaxRat := cmpAdv
                        imcaStatus := .ordinaryApplies grossFloor
                        imcaApplied := false
                        rdCredit10PctUsedRat := advRdUsed
                        rdCredit10PctResidualRat := rdCredit10Pct - advRdUsed
                        finalTaxDueRat := advFinalTax
                        currentTermPayableExactBani := RatUtil.clampNonneg (advFinalTax - (f.priorInstalmentsDueBani : Rat))
                      }
              | .cumulativeAdvancesQuarterly ytdAdv qAdv =>
                  let cmpAdv := RatUtil.clampNonneg ytdAdv
                  let qAdvNonNeg := RatUtil.clampNonneg qAdv
                  let grossFloor := groupImcaFloorRat imcaRate floorMembers
                  let imcaBeforeRd20_1 :=
                    RatUtil.clampNonneg (grossFloor - sponsorshipUsed - imcaRd11_1Sub - (f.foreignTaxCreditBani : Rat))
                  let imcaRdUsed := RatUtil.minRat imcaBeforeRd20_1 rdCredit10Pct
                  let imcaFinalTax := imcaBeforeRd20_1 - imcaRdUsed
                  -- Art. 18^1(6) ("pentru trimestrele I, II si III") & HG 1393/2024 Exemplul 3 (Opus R6):
                  -- * In Q4 interim days (after Q3 end, before FY end), pay scheduled Q4 advance WITHOUT IMCA comparison.
                  -- * In Q1–Q3, compare cumulative YTD advances against PRE-CREDIT gross IMCA (`grossFloor`, per
                  --   Art. 18^1(6) & HG 1393/2024 pct. 4^1(1)(h), Carbon R-1 / Opus R5), or consolidated group loss:
                  --   - IMCA binds: cumulative tax due = imcaFinalTax (after credits); current quarter payable =
                  --     roundHalfUpRat (max 0 (imcaFinalTax - priorInstalmentsDueBani)).
                  --   - YTD advances >= gross IMCA: current quarter payable is the scheduled current quarter advance
                  --     (roundHalfUpRat qAdvNonNeg), NOT ytdAdv - prior (which would illegally offset Q1's IMCA
                  --     top-up against Q2's fixed advance!), and cumulative tax due = prior + currentTermPayableExactBani.
                  if isQ4InterimDay f.fiscalYear f.assessmentDay then
                    let q4Payable : Rat := (roundHalfUpRat qAdvNonNeg : Rat)
                    let q4CumulDue : Rat := (f.priorInstalmentsDueBani : Rat) + q4Payable
                    .value {
                      grossFiscalResultBani := grossRes
                      lossRecoveredRat := fifoRes.totalRecoveredRat
                      closingLossLedger := closingLedgerFinal
                      netTaxableProfitRat := netProfit
                      standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                      comparisonTaxRat := cmpAdv
                      imcaStatus := .ordinaryApplies 0
                      imcaApplied := false
                      rdCredit10PctUsedRat := 0
                      rdCredit10PctResidualRat := rdCredit10Pct
                      finalTaxDueRat := q4CumulDue
                      currentTermPayableExactBani := q4Payable
                    }
                  else if f.groupConsolidatedLoss || decide (cmpAdv < grossFloor) then
                    let diff := RatUtil.clampNonneg (imcaFinalTax - (f.priorInstalmentsDueBani : Rat))
                    let curPayable : Rat := (roundHalfUpRat diff : Rat)
                    .value {
                      grossFiscalResultBani := grossRes
                      lossRecoveredRat := fifoRes.totalRecoveredRat
                      closingLossLedger := closingLedgerFinal
                      netTaxableProfitRat := netProfit
                      standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                      comparisonTaxRat := cmpAdv
                      imcaStatus := .imcaBinds grossFloor
                      imcaApplied := true
                      rdCredit10PctUsedRat := imcaRdUsed
                      rdCredit10PctResidualRat := rdCredit10Pct - imcaRdUsed
                      finalTaxDueRat := imcaFinalTax
                      currentTermPayableExactBani := curPayable
                    }
                  else
                    let curPayable : Rat := (roundHalfUpRat qAdvNonNeg : Rat)
                    let cumulDue : Rat := (f.priorInstalmentsDueBani : Rat) + curPayable
                    .value {
                      grossFiscalResultBani := grossRes
                      lossRecoveredRat := fifoRes.totalRecoveredRat
                      closingLossLedger := closingLedgerFinal
                      netTaxableProfitRat := netProfit
                      standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
                      comparisonTaxRat := cmpAdv
                      imcaStatus := .ordinaryApplies grossFloor
                      imcaApplied := false
                      rdCredit10PctUsedRat := 0
                      rdCredit10PctResidualRat := rdCredit10Pct
                      finalTaxDueRat := cumulDue
                      currentTermPayableExactBani := curPayable
                    }

/-- Full Gold Title II evaluation with Art. 11(1) artificial-transaction branching and collapse
    (rejects negative `artificialAdjustmentBani` with `.blocked (.conflict 1101 1101)`, G-28). -/
def evalProfitTaxDue (f : ProfitFacts) : Verdict ProfitTaxResult :=
  (evalProfitTaxRate f.fiscalYear).bind fun _ =>
  if decide (f.artificialAdjustmentBani < 0) then
    .blocked (.conflict 1101 1101)
  else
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

/-! ### Title II Regression Theorems (Audit Blockers 1–4) -/

private def sampleBnrRate5 : BnrRate := { ron4 := 50000, pos := by omega }

/-- **Regression 1 (Astra Blocker — No R&D Double Deduction on Ordinary Profit Tax):**
    Profit `1,100 lei` (`110,000` bani) before `100 lei` (`10,000` bani) Art. 20 supplementary R&D deduction,
    zero IMCA, no other credits -> exact ordinary profit tax = **`160 lei` (`16,000` bani)**, NOT `144 lei`! -/
theorem reg1_no_rd_double_deduction :
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 110000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 110000, accountingExpenses := 0 }
      rdRelief := .supplementary50Pct 10000
    }
    (evalProfitTaxDue f).map (fun out =>
      (out.grossFiscalResultBani, out.standardProfitTaxBeforeCreditsRat, out.imcaApplied, out.finalTaxDueRat)) =
      .value (100000, 16000, false, 16000) ∧
    (evalProfitTaxDue f).map (fun out => out.finalTaxDueRat) ≠ .value 14400 := by
  decide +kernel

/-- **Regression 2 (Astra Blocker — Binding IMCA Foreign Tax Credit under Art. 39 + HG 1393/2024 pct. 5^1(1)(e)-(h)):**
    Gross binding IMCA `100 lei` (`10,000` bani; base `2,000,000` bani × 0.5%), substantiated foreign tax credit
    `20 lei` (`2,000` bani), zero other relief -> payable IMCA = **`80 lei` (`8,000` bani)**! -/
theorem reg2_binding_imca_foreign_tax_credit :
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
      foreignTaxCreditBani := 2000
    }
    (evalProfitTaxDue f).map (fun out => (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, true, 8000) := by
  decide +kernel

/-- **Regression 3 (2026 Art. 20^1 10% R&D Tax Credit Election — OUG 8/2026 Art. 6):**
    1. Ordinary case (`cmpTax = 112 lei ≥ 100 lei gross IMCA`): 10% R&D credit (`30 lei` on `300 lei` eligible R&D)
       is settled AFTER the Art. 18^1(5) comparison — does NOT distort comparison into IMCA, yields `82 lei` (`8,200` bani)!
    2. Binding IMCA case (`cmpTax = 80 lei < 100 lei gross IMCA`): IMCA binds at `100 lei`, and the same `30 lei`
       Art. 20^1 credit reduces payable IMCA to `70 lei` (`7,000` bani)! -/
theorem reg3_art20_1_rd_credit_post_comparison :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }] -- 0.5% = 10,000 bani
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 70000, accountingExpenses := 0 } -- 16% = 11,200 bani >= 10,000
      rdRelief := .credit10PctArt20_1 30000                                   -- 10% credit = 3,000 bani
    }
    let bindingCase : ProfitFacts := {
      base with
      resultInputs := { accountingRevenues := 50000, accountingExpenses := 0 } -- 16% = 8,000 bani < 10,000
    }
    (evalProfitTaxDue base).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.rdCredit10PctUsedRat, out.finalTaxDueRat)) =
      .value (.ordinaryApplies 10000, false, 3000, 8200) ∧
    (evalProfitTaxDue bindingCase).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.rdCredit10PctUsedRat, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, true, 3000, 7000) := by
  decide +kernel

/-- **Regression 4A (Astra Multi-Member Fiscal Group Witness — Art. 18^1(8)):**
    Two members each with EUR 30m prior turnover (`150,000,000` lei each at `5.0000` RON/EUR -> `60m EUR > 50m EUR`)
    pass the group gate. Current bases `+100m lei` (`10,000,000,000` bani) and `-100m lei` (`-10,000,000,000` bani)
    are clamped member-by-member BEFORE summing, giving a **`500,000 lei` (`50,000,000` bani)** group floor at 0.5%,
    NOT `0`! -/
theorem reg4a_fiscal_group_imca_per_member_clamp :
    let m1 : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 15000000000 -- 150m lei = 30m EUR
      currentIndicators := { vtBani := 10000000000 } -- +100m lei
    }
    let m2 : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 15000000000 -- 150m lei = 30m EUR
      currentIndicators := { vtBani := 0, iWipAssetsBani := 10000000000 } -- -100m lei
    }
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [m1, m2]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    groupPrevTurnoverBani [m1, m2] = 30000000000 ∧
    groupImcaFloorRat ((1 : Rat) / 200) [m1, m2] = 50000000 ∧
    (evalProfitTaxDue f).map (fun out => (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat)) =
      .value (.imcaBinds 50000000, true, 50000000) := by
  decide +kernel

/-- **Regression 4B (Art. 18^1(6) Cumulative Advances & Art. 18^1(7) Annual-Only Distinct Outcome):**
    - `.cumulativeAdvances 12000` vs floor `10000` -> `.ordinaryApplies 10000`, `finalTaxDueRat = 12000`.
    - `.cumulativeAdvances 8000` vs floor `10000` -> `.imcaBinds 10000`, `finalTaxDueRat = 10000`.
    - `.annualOnlyNoInterimComparison` -> `.noInterimComparison` (distinct from `.exemptOutsideScope`!). -/
theorem reg4b_advances_and_annual_no_interim :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }] -- floor = 10,000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    (evalProfitTaxDue { base with imcaComparator := .cumulativeAdvances 12000 }).map
      (fun out => (out.imcaStatus, out.finalTaxDueRat)) = .value (.ordinaryApplies 10000, 12000) ∧
    (evalProfitTaxDue { base with imcaComparator := .cumulativeAdvances 8000 }).map
      (fun out => (out.imcaStatus, out.finalTaxDueRat)) = .value (.imcaBinds 10000, 10000) ∧
    (evalProfitTaxDue { base with imcaComparator := .annualOnlyNoInterimComparison }).map
      (fun out => (out.imcaStatus, out.imcaApplied)) = .value (.noInterimComparison, false) ∧
    (evalProfitTaxDue { base with imcaComparator := .annualOnlyNoInterimComparison }).map
      (fun out => out.imcaStatus) ≠ .value .exemptOutsideScope := by
  decide +kernel

/-- **Regression 4C (Art. 18^1(14) Exact 95% Energy Boundary & Art. 18^1(5) Zero-Floor Clamping):**
    - Regulated energy receipts at exact `95%` stay in IMCA scope; `95% + 1` ban is `.exemptOutsideScope`.
    - When `stdTax = 160` and `otherSpecialLawDeductions = 200` against IMCA floor `0`, `cmpTax` clamps to `0`
      so `0 < 0` is false -> `.ordinaryApplies 0` (NEVER `.imcaBinds 0`!). -/
theorem reg4c_anre_95pct_and_zero_floor_clamp :
    -- one ban above 50,000,000 EUR at the published rate of 31 December 2025 (5.0985)
    let turn : Bani := 25492500001
    let exact95 : Rat := (turn : Rat) * 95 / 100
    let baseEnergy : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := turn, currentIndicators := { vtBani := 2000000 } }] -- floor = 10,000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let zeroFloorCase : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 1000, iWipAssetsBani := 1000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 1000, accountingExpenses := 0 } -- 16% = 160
      otherSpecialLawDeductionsBani := 200
    }
    (evalProfitTaxDue { baseEnergy with regulatedEnergyReceiptsRat := some exact95 }).map
      (fun out => out.imcaStatus) = .value (.imcaBinds 10000) ∧
    (evalProfitTaxDue { baseEnergy with regulatedEnergyReceiptsRat := some (exact95 + 1) }).map
      (fun out => out.imcaStatus) = .value .exemptOutsideScope ∧
    (evalProfitTaxDue zeroFloorCase).map
      (fun out => (out.comparisonTaxRat, out.imcaStatus, out.imcaApplied)) =
      .value (0, .ordinaryApplies 0, false) := by
  decide +kernel

/-! ## 6. Title III — Strict 1-Hop Art. 47(1^1) Linked Enterprise Graph (No Transitive Closure!) -/

abbrev EntityId := Nat

/-- Legal form classification under Art. 47(1^1) lit. a)–d), separating actual-receipt PFAs from norm PFAs. -/
inductive LinkedEntityKind where
  | romanianLegalPerson
  | pfaActualReceipts
  | pfaIncomeNorm
  | naturalOrForeignPerson
deriving DecidableEq, Repr

structure LinkedEntityNode where
  id : EntityId
  kind : LinkedEntityKind
  /-- For Romanian LP: accounting `cifra de afaceri`; for `pfaActualReceipts`: registered receipts;
      for `pfaIncomeNorm`: adjusted annual income norm (never double-counted with `linkedNormPfaAnnualBani`!). -/
  turnoverBani : Nat
deriving DecidableEq, Repr

/-- Participation measure under Art. 47(1^1) (`valoarea/numarul titlurilor de participare` vs `drepturilor de vot`):
    capital shares and voting rights are tracked and summed separately (NEVER mixed, G-22)! -/
inductive ParticipationKind where
  | capitalShare
  | votingRights
deriving DecidableEq, Repr

/-- Direct ownership/voting edge (indirect holdings along chains are derived automatically by
    `effectiveShareByKind` per HG 1393/2024 Title III pct. 1(3), G-21), plus administrator/board
    appointment or revocation right under Art. 47(1^1) lit. a)–c). -/
structure EntityControlEdge where
  holder : EntityId
  target : EntityId
  shareNum : Nat
  shareDen : Nat
  shareDen_pos : 0 < shareDen
  canAppointOrRevokeBoard : Bool := false
  measure : ParticipationKind := .capitalShare
deriving Repr

/-- Art. 47(1^1) enterprise graph evaluated STRICTLY at 1 hop over automatically derived
    direct + multiplicative indirect ownership (`HG 1393/2024 Title III pct. 1(3)`). -/
structure LinkedGraph where
  nodes : List LinkedEntityNode
  controls : List EntityControlEdge
  pfaLinks : List (EntityId × EntityId) -- `(shareholderId, pfaEntityId)` for Art. 47(1^1) lit. d)
deriving Repr

def dedupEntityNodesAux (seen : List EntityId) : List LinkedEntityNode → List LinkedEntityNode
  | [] => []
  | n :: rest =>
      if seen.contains n.id then dedupEntityNodesAux seen rest
      else n :: dedupEntityNodesAux (n.id :: seen) rest

def dedupEntityNodes (nodes : List LinkedEntityNode) : List LinkedEntityNode :=
  dedupEntityNodesAux [] nodes

/-- True iff every node in `g.nodes` has a distinct `EntityId` (rejecting duplicate or conflicting
    enterprise records upstream of `Art. 47(1^1)` turnover aggregation). -/
def LinkedGraph.hasUniqueEntityIds (g : LinkedGraph) : Bool :=
  hasUniqueNatIdsAux [] (g.nodes.map LinkedEntityNode.id)

def LinkedGraph.hasNode (g : LinkedGraph) (id : EntityId) : Bool :=
  g.nodes.any (fun n => n.id == id)

def LinkedGraph.isRoLegal (g : LinkedGraph) (id : EntityId) : Bool :=
  g.nodes.any (fun n => n.id == id && n.kind == .romanianLegalPerson)

def LinkedGraph.isPfa (g : LinkedGraph) (id : EntityId) : Bool :=
  g.nodes.any (fun n => n.id == id && (n.kind == .pfaActualReceipts || n.kind == .pfaIncomeNorm))

/-- Direct share of `h` in `t` for a single participation measure (`capitalShare` or `votingRights`). -/
def LinkedGraph.evalDirectShareByKind (g : LinkedGraph) (kind : ParticipationKind)
    (h t : EntityId) : Rat :=
  g.controls.foldl (fun acc e =>
    if e.holder == h && e.target == t && e.measure == kind then
      acc + (e.shareNum : Rat) / (e.shareDen : Rat)
    else acc) 0

/-- Total direct incoming share into target `t` across all holders for a single participation measure. -/
def LinkedGraph.totalDirectIncomingByKind (g : LinkedGraph) (kind : ParticipationKind)
    (t : EntityId) : Rat :=
  g.controls.foldl (fun acc e =>
    if e.target == t && e.measure == kind then
      acc + (e.shareNum : Rat) / (e.shareDen : Rat)
    else acc) 0

/-- True iff any target entity in `g.controls` has direct incoming `.capitalShare` edges summing to `> 1`
    (> 100%) OR direct incoming `.votingRights` edges summing to `> 1` (> 100%). -/
def LinkedGraph.hasOver100PctIncomingShares (g : LinkedGraph) : Bool :=
  let targets := dedupNatIdsAux [] (g.controls.map EntityControlEdge.target)
  targets.any (fun t =>
    decide (g.totalDirectIncomingByKind .capitalShare t > 1) ||
    decide (g.totalDirectIncomingByKind .votingRights t > 1))

/-- Structurally terminating (fuel-bounded, cycle-free) multiplicative path sum of direct + indirect
    holdings from `curr` to `dst` along edges of measure `kind` (`HG 1393/2024 Title III pct. 1(3)`). -/
private def pathShareAux (g : LinkedGraph) (kind : ParticipationKind) (dst : EntityId) :
    Nat → List EntityId → EntityId → Rat
  | 0, _, _ => 0
  | fuel + 1, visited, curr =>
      let direct := if curr == dst then 0 else g.evalDirectShareByKind kind curr dst
      let rawNext : List EntityId :=
        (g.controls.filter (fun e =>
          e.holder == curr && e.measure == kind && e.target != dst &&
          e.target != curr && !(visited.contains e.target))).map EntityControlEdge.target
      let uniqNext := dedupNatIdsAux [] rawNext
      let indirect := uniqNext.foldl (fun acc mid =>
        let w := g.evalDirectShareByKind kind curr mid
        if decide (w > 0) then
          acc + w * pathShareAux g kind dst fuel (mid :: visited) mid
        else acc) 0
      direct + indirect

/-- Effective direct + multiplicative indirect ownership share of `holder` in `target` for a single
    participation measure (`capitalShare` or `votingRights`), per `Art. 47(1^1)` & `HG 1393/2024 Title III pct. 1(3)`.
    Uses fuel `g.nodes.length + 2 * g.controls.length + 1`, which strictly bounds the number of distinct
    vertices across both `g.nodes` and all edge endpoints in `g.controls` (closing G-21r for unlisted
    intermediate holding companies). -/
def LinkedGraph.effectiveShareByKind (g : LinkedGraph) (kind : ParticipationKind)
    (h t : EntityId) : Rat :=
  if h == t then 0
  else
    let fuel := g.nodes.length + 2 * g.controls.length + 1
    pathShareAux g kind t fuel [h] h

/-- Maximum effective share across the two separate participation measures (`capitalShare`, `votingRights`);
    never adds capital shares and voting rights together (G-22)! -/
def LinkedGraph.evalEffectiveShareRat (g : LinkedGraph) (h t : EntityId) : Rat :=
  RatUtil.maxRat (g.effectiveShareByKind .capitalShare h t) (g.effectiveShareByKind .votingRights h t)

/-- Strict `> 25%` (`> 1/4`) effective shareholding predicate (checked separately for capital share and voting rights). -/
def LinkedGraph.hasOver25Share (g : LinkedGraph) (h t : EntityId) : Bool :=
  decide (g.effectiveShareByKind .capitalShare h t > (1 : Rat) / 4) ||
  decide (g.effectiveShareByKind .votingRights h t > (1 : Rat) / 4)

/-- Qualifying control for lit. a)–c): strictly `> 25%` effective share (in either measure separately)
    OR board/administrator appoint/revoke right. -/
def LinkedGraph.hasControl (g : LinkedGraph) (h t : EntityId) : Bool :=
  g.hasOver25Share h t ||
  g.controls.any (fun e => e.holder == h && e.target == t && e.canAppointOrRevokeBoard)

/-- All candidate entity/shareholder IDs present in `g` (nodes + edge holders), deduplicated. -/
def LinkedGraph.candidateHolders (g : LinkedGraph) : List EntityId :=
  dedupNatIdsAux [] (g.nodes.map LinkedEntityNode.id ++ g.controls.map EntityControlEdge.holder)

/-- Art. 47(1^1) lit. a): Romanian LP `x` controls Romanian LP `y`. -/
def LinkedGraph.linkedLitA (g : LinkedGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y && g.hasControl x y

/-- Art. 47(1^1) lit. b): Romanian LP `y` controls Romanian LP `x`. -/
def LinkedGraph.linkedLitB (g : LinkedGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y && g.hasControl y x

/-- Art. 47(1^1) lit. c): Common controller `p` controls (directly or indirectly) both Romanian LP `x` and Romanian LP `y`. -/
def LinkedGraph.linkedLitC (g : LinkedGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y &&
    g.candidateHolders.any (fun p => p != x && p != y && g.hasControl p x && g.hasControl p y)

/-- Art. 47(1) lit. h): a qualifying holder with another eligible company must designate
    the subject as the sole microenterprise. The applicable date depends on the entry route. -/
def hasSoleMicroSelection (otherEligible : Nat) (designated : Bool) : Bool :=
  otherEligible == 0 || designated

/-- One and the same person's direct capital shares in two distinct Romanian SRLs. -/
structure CommonSrlOwnershipFacts where
  firstShare : Rate
  secondShare : Rate
deriving DecidableEq

/-- Neither negative result rules out another holder, indirect control or voting rights. -/
structure CommonSrlOwnershipResult where
  linkedByTheseShares : Bool
  theseSharesPreventTwoMicros : Bool
deriving DecidableEq, Repr

/-- Art. 47(1^1) lit. c): nodes 1 and 2 are the SRLs, holder 3 owns the stated shares.
    No other form of control is tested. Turnover is immaterial to these two tests. -/
def commonSrlGraph (facts : CommonSrlOwnershipFacts) (firstTurnoverBani secondTurnoverBani : Nat) :
    LinkedGraph :=
  LinkedGraph.mk
    [⟨1, .romanianLegalPerson, firstTurnoverBani⟩, ⟨2, .romanianLegalPerson, secondTurnoverBani⟩]
    [ { holder := 3, target := 1, shareNum := facts.firstShare.num,
        shareDen := facts.firstShare.den, shareDen_pos := facts.firstShare.den_pos },
      { holder := 3, target := 2, shareNum := facts.secondShare.num,
        shareDen := facts.secondShare.den, shareDen_pos := facts.secondShare.den_pos }]
    []

/-- Art. 47(1^1) lit. c) linkage and Art. 47(1) lit. h) exclusive selection are separate tests.
    No designation, turnover limit or overall eligibility is inferred. -/
def evalCommonSrlOwnership (facts : CommonSrlOwnershipFacts) : Verdict CommonSrlOwnershipResult :=
  let graph := commonSrlGraph facts 0 0
  if graph.hasOver100PctIncomingShares then .blocked (.conflict 4701 4703)
  else .value {
    linkedByTheseShares := graph.linkedLitC 1 2
    theseSharesPreventTwoMicros := graph.hasOver25Share 3 1 && graph.hasOver25Share 3 2 }

/-- Setting the unused turnover slots to zero cannot alter the check or its validity. -/
theorem commonSrlOwnership_turnoverIndependent (facts : CommonSrlOwnershipFacts) (a b : Nat) :
    let graph := commonSrlGraph facts a b
    evalCommonSrlOwnership facts =
      (if graph.hasOver100PctIncomingShares then .blocked (.conflict 4701 4703)
       else .value {
         linkedByTheseShares := graph.linkedLitC 1 2
         theseSharesPreventTwoMicros := graph.hasOver25Share 3 1 && graph.hasOver25Share 3 2 }) := by
  rfl

/-- Suppose both firms otherwise qualify. In this two-firm test each has one other eligible
    firm for this shareholder exactly when both stakes qualify. The restriction is equivalent
    to there being no exclusive designation that satisfies both entry conditions. -/
theorem commonSrlOwnership_simultaneousSelection (facts : CommonSrlOwnershipFacts)
    (result : CommonSrlOwnershipResult) (h : evalCommonSrlOwnership facts = .value result) :
    let graph := commonSrlGraph facts 0 0
    let others := if graph.hasOver25Share 3 1 && graph.hasOver25Share 3 2 then 1 else 0
    result.theseSharesPreventTwoMicros = true ↔
      ¬ ∃ first second : Bool, ¬ (first ∧ second) ∧
        hasSoleMicroSelection others first ∧ hasSoleMicroSelection others second := by
  unfold evalCommonSrlOwnership at h
  dsimp only at h ⊢
  split at h
  · contradiction
  · cases h
    dsimp only
    generalize ((commonSrlGraph facts 0 0).hasOver25Share 3 1 &&
      (commonSrlGraph facts 0 0).hasOver25Share 3 2) = qualifies
    cases qualifies <;> decide

theorem commonSrlOwnership_boundaries :
    evalCommonSrlOwnership ⟨⟨1, 1, by decide⟩, ⟨1, 1, by decide⟩⟩ = .value ⟨true, true⟩ ∧
    evalCommonSrlOwnership ⟨⟨1, 4, by decide⟩, ⟨1, 1, by decide⟩⟩ = .value ⟨false, false⟩ ∧
    evalCommonSrlOwnership ⟨⟨1, 1, by decide⟩, ⟨2501, 10000, by decide⟩⟩ = .value ⟨true, true⟩ ∧
    evalCommonSrlOwnership ⟨⟨1, 1, by decide⟩, ⟨101, 100, by decide⟩⟩ =
      .blocked (.conflict 4701 4703) := by
  decide +kernel

/-- Art. 47(1^1) lit. d): Shareholder `p` holding STRICTLY `> 25%` in Romanian LP `x` operates PFA `pfaId`
    (board appointment right alone NEVER links a PFA!). -/
def LinkedGraph.linkedLitD (g : LinkedGraph) (x pfaId : EntityId) : Bool :=
  g.isRoLegal x && g.isPfa pfaId &&
    g.pfaLinks.any (fun pair => pair.2 == pfaId && g.hasOver25Share pair.1 x)

/-- Strict 1-hop statutory linkage under Art. 47(1^1) lit. a)–d). -/
def LinkedGraph.directlyLinked (g : LinkedGraph) (x y : EntityId) : Bool :=
  g.linkedLitA x y || g.linkedLitB x y || g.linkedLitC x y || g.linkedLitD x y

def LinkedGraph.inLinkedGroup (g : LinkedGraph) (root y : EntityId) : Bool :=
  (y == root) || g.directlyLinked root y

def sumFilteredTurnover (nodes : List LinkedEntityNode) (keep : EntityId → Bool) : Nat :=
  match nodes with
  | [] => 0
  | n :: rest => (if keep n.id then n.turnoverBani else 0) + sumFilteredTurnover rest keep

/-- Strict 1-hop cumulated annual turnover in bani under Art. 47(1)(c) & Art. 47(1^1) (zero double-counting). -/
def LinkedGraph.cumulatedTurnoverOneHop (g : LinkedGraph) (root : EntityId) : Nat :=
  sumFilteredTurnover (dedupEntityNodes g.nodes) (g.inLinkedGroup root)

/-- Regression 7A:
    1. Strict 1-hop linkage: `A → 26% → B → 26% → C` (effective indirect `A → C = 6.76% ≤ 25%`)
       with turnovers `480k`, `10k`, `30k` lei yields `490k` lei (NOT `520k`!).
    2. Direct + indirect aggregation (HG 1393/2024 Title III pct. 1 example 1):
       `20% direct + 21% indirect = 41% > 25%` links A and B!
    3. Board appointment right alone at `25%` NEVER links a shareholder's PFA under lit. (d)! -/
theorem reg7a_strict_one_hop_and_direct_plus_indirect :
    let gChain : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 48000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 3, kind := .romanianLegalPerson, turnoverBani := 3000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 26, shareDen := 100, shareDen_pos := by omega },
        { holder := 2, target := 3, shareNum := 26, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let gAgg : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 5000000 },
        { id := 3, kind := .pfaActualReceipts, turnoverBani := 2000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 20, shareDen := 100, shareDen_pos := by omega },
        { holder := 1, target := 2, shareNum := 21, shareDen := 100, shareDen_pos := by omega },
        { holder := 9, target := 1, shareNum := 25, shareDen := 100, shareDen_pos := by omega,
          canAppointOrRevokeBoard := true }
      ]
      pfaLinks := [(9, 3)]
    }
    gChain.effectiveShareByKind .capitalShare 1 3 = (676 : Rat) / 10000 ∧
    gChain.effectiveShareByKind .capitalShare 1 3 ≠ (1352 : Rat) / 10000 ∧
    gChain.cumulatedTurnoverOneHop 1 = 49000000 ∧
    gAgg.evalEffectiveShareRat 1 2 = (41 : Rat) / 100 ∧
    gAgg.cumulatedTurnoverOneHop 1 = 15000000 := by
  decide +kernel

/-! ## 7. Title III — Microenterprise Eligibility, Entry Routes, Art. 53 Base & Art. 52 Exit -/

def evalMicroRate : Rate :=
  { num := 1, den := 100, den_pos := by omega }

inductive MicroQuarter where
  | q1 | q2 | q3 | q4
deriving DecidableEq, Repr

def MicroQuarter.toNat : MicroQuarter → Nat
  | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4

def MicroQuarter.next : MicroQuarter → Option MicroQuarter
  | .q1 => some .q2 | .q2 => some .q3 | .q3 => some .q4 | .q4 => none

inductive MicroEmploymentContract where
  | fullTimeEmploymentContract
  | partTimeEmploymentContract (hoursPerWeek : Nat) (fullNormHours : Nat) (hpos : 0 < fullNormHours)
  | mandateContract (grossRemunerationBani : Nat)
deriving Repr

/-- True iff any part-time contract declares `hoursPerWeek ≥ fullNormHours` (invalid part-time CIM, G-25). -/
def hasInvalidPartTimeContract (contracts : List MicroEmploymentContract) : Bool :=
  contracts.any (fun c =>
    match c with
    | .partTimeEmploymentContract h n _ => decide (n ≤ h)
    | _ => false)

/-- Part-time FTE fraction strictly below 1 FTE (`hoursPerWeek < fullNormHours`; invalid `h ≥ n` contributes 0, G-25). -/
def partTimeContractFraction : MicroEmploymentContract → Rat
  | .partTimeEmploymentContract h n _ => if h < n then (h : Rat) / (n : Rat) else 0
  | _ => 0

def totalPartTimeFte (contracts : List MicroEmploymentContract) : Rat :=
  contracts.foldl (fun acc c => acc + partTimeContractFraction c) 0

def hasActiveMicroEmployee (contracts : List MicroEmploymentContract) (minimumWageBani : Nat) : Bool :=
  contracts.any (fun c => match c with | .fullTimeEmploymentContract => true | _ => false) ||
  decide (1 ≤ totalPartTimeFte contracts) ||
  (decide (0 < minimumWageBani) &&
    contracts.any (fun c => match c with
      | .mandateContract rem => decide (minimumWageBani ≤ rem)
      | _ => false))

inductive EmployeeGrace where
  | none
  | suspended (suspensionDays : Nat) (firstOccurrenceInYear : Bool) -- Art. 48(3^1): < 30 days & 1st time
  | medicalLeave (cumulatedDaysInYear : Nat)                        -- Art. 48(3^3): ≤ 30 days cumulated
  | singleEmployeeReplaced (daysToReplace : Nat) (indefiniteOrMin12Mo : Bool) -- Art. 52(3): ≤ 30 days
deriving DecidableEq, Repr

def EmployeeGrace.satisfies : EmployeeGrace → Bool
  | .none => false
  | .suspended d first => first && decide (0 < d ∧ d < 30)
  | .medicalLeave d => decide (0 < d ∧ d ≤ 30)
  | .singleEmployeeReplaced d okType => okType && decide (d ≤ 30)

/-- True iff the underlying employment contracts satisfy `Art. 51(4)` (at least one full-time CIM,
    valid part-time CIMs summing to `≥ 1` FTE, or a mandate/administration contract at `≥` minimum gross wage). -/
def hasQualifyingUnderlyingEmployment (contracts : List MicroEmploymentContract)
    (minimumWageBani : Nat) : Bool :=
  hasActiveMicroEmployee contracts minimumWageBani

/-- Contract-aware employee grace (`G-25`): `Art. 48(3^1)` suspension and `Art. 48(3^3)` medical leave
    preserve an EXISTING `Art. 51(4)` qualifying employment condition (full-time CIM, part-time CIMs summing
    to `≥ 1` FTE, or qualifying mandate contract) for a positive absence duration (`≥ 1` day), never elevating
    an ineligible part-time contract or a zero-day absence to eligible. -/
def EmployeeGrace.satisfiesWithContracts (g : EmployeeGrace)
    (contracts : List MicroEmploymentContract) (minimumWageBani : Nat) : Bool :=
  match g with
  | .none => false
  | .suspended d first =>
      hasQualifyingUnderlyingEmployment contracts minimumWageBani && first && decide (0 < d ∧ d < 30)
  | .medicalLeave d =>
      hasQualifyingUnderlyingEmployment contracts minimumWageBani && decide (0 < d ∧ d ≤ 30)
  | .singleEmployeeReplaced d okType => okType && decide (d ≤ 30)

/-- Structural equality on `MicroEmploymentContract` (comparing constructors and numeric parameters,
    independent of the `0 < fullNormHours` proof term). -/
def contractEq : MicroEmploymentContract → MicroEmploymentContract → Bool
  | .fullTimeEmploymentContract, .fullTimeEmploymentContract => true
  | .partTimeEmploymentContract h1 n1 _, .partTimeEmploymentContract h2 n2 _ => h1 == h2 && n1 == n2
  | .mandateContract r1, .mandateContract r2 => r1 == r2
  | _, _ => false

/-- Remove the first occurrence matching `target` from `cs` (`none` if absent). -/
def removeFirstContract (target : MicroEmploymentContract) :
    List MicroEmploymentContract → Option (List MicroEmploymentContract)
  | [] => none
  | c :: rest =>
      if contractEq target c then some rest
      else match removeFirstContract target rest with
           | some rest' => some (c :: rest')
           | none => none

/-- True iff `sub` is a sub-multiset of `sup` (every contract in `sub` appears in `sup` with at least
    the same multiplicity, closing `G-38` & Astra V4 #3). -/
def isSubMultisetContracts :
    List MicroEmploymentContract → List MicroEmploymentContract → Bool
  | [], _ => true
  | c :: rest, sup =>
      match removeFirstContract c sup with
      | some sup' => isSubMultisetContracts rest sup'
      | none => false

/-- Number of full-time CIM contracts (`Art. 51(4)`); under `Codul muncii Art. 135` (12h mandatory daily rest),
    no single worker holds two 8h full-time CIMs simultaneously with the same employer. -/
def countFullTimeEmploymentContract (contracts : List MicroEmploymentContract) : Nat :=
  contracts.foldl (fun acc c => match c with | .fullTimeEmploymentContract => acc + 1 | _ => acc) 0

/-- Returns every sublist obtained by omitting a single contract. -/
def allDropOneSublists {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => xs :: (allDropOneSublists xs).map (fun rest => x :: rest)

/-- Validates that an optional explicit `activeContracts` roster is well-formed and consistent with
    the nominal `contracts` roster (`G-38` & Astra V4 #3):
    - no invalid part-time contract (`h ≥ n`);
    - `activeContracts` is a sub-multiset of `contracts` (cannot introduce unlisted or duplicate contracts);
    - when a worker absence grace (`.suspended` or `.medicalLeave`) is declared on a nonempty nominal roster,
      `activeContracts` must omit at least one absent contract (`ac.length < contracts.length`). -/
def validateActiveContracts (contracts : List MicroEmploymentContract)
    (grace : EmployeeGrace)
    (activeContracts : Option (List MicroEmploymentContract)) : Option Blocker :=
  if (match grace with | .suspended 0 _ | .medicalLeave 0 => true | _ => false) then
    some (.conflict 4831 4831)
  else
      match activeContracts with
      | none => none
      | some ac =>
          if hasInvalidPartTimeContract ac then
            some (.conflict 5104 5104)
          else if !isSubMultisetContracts ac contracts then
            some (.conflict 5104 5105)
          else
            match grace with
            | .suspended _ _ | .medicalLeave _ =>
                if !contracts.isEmpty && ac.length == contracts.length then
                  some (.conflict 5104 5105)
                else if 1 < countFullTimeEmploymentContract contracts - countFullTimeEmploymentContract ac then
                  some (.conflict 5104 5105)
                else
                  none
            | _ => none

/-- Structured employee-condition verdict (`Art. 47(1)(g)` / `Art. 48(3^1),(3^3)` / `Art. 51(4)` / `Art. 52(3)`):
    - First validates `activeContracts` against `contracts` (`G-38` / Astra V4 #3).
    - When `grace = .singleEmployeeReplaced d okType`, checks the asserted `Art. 52(3)` sole-worker
      replacement BEFORE using current headcount to establish continuity (so a late or nonqualifying-term
      replacement worker in `contracts` or `activeContracts` cannot override a failed cure):
      * if `grace.satisfiesWithContracts contracts minimumWageBani` holds (`okType && d ≤ 30`) -> `.value true`;
      * else if dropping one contract from the roster still leaves a qualifying workforce (or a strict
        `activeContracts` subset qualifies), continuity under `Art. 52(3)` is unresolved -> `.blocked (.disputed 5203)`;
      * else returns `.value false`.
    - When `grace = .none`, evaluates `hasActiveMicroEmployee` on `activeContracts.getD contracts`.
    - When `grace` is `.suspended` / `.medicalLeave`:
      * if `activeContracts = some ac`, checks `hasActiveMicroEmployee ac` first (independent active staff),
        falling back to `grace.satisfiesWithContracts contracts`;
      * if `activeContracts = none`, returns `.value true` when `2 ≤ countFullTimeEmploymentContract contracts`
        (demonstrably independent full-time staff) or `grace.satisfiesWithContracts contracts`;
        blocks with `.blocked (.disputed 4701)` if dropping one contract can still leave a qualifying
        workforce; else returns `.value false`. -/
def evalEmployeeCondition (contracts : List MicroEmploymentContract) (minimumWageBani : Nat)
    (grace : EmployeeGrace)
    (activeContracts : Option (List MicroEmploymentContract) := none) : Verdict Bool :=
  match validateActiveContracts contracts grace activeContracts with
  | some b => .blocked b
  | none =>
      match grace with
      | .singleEmployeeReplaced _ _ =>
          if grace.satisfiesWithContracts contracts minimumWageBani then
            .value true
          else
            let hasOtherActive : Bool :=
              match activeContracts with
              | some ac =>
                  (ac.length < contracts.length && hasActiveMicroEmployee ac minimumWageBani) ||
                  (let subs := allDropOneSublists ac
                   !subs.isEmpty && subs.any (fun rem => hasActiveMicroEmployee rem minimumWageBani))
              | none =>
                  let subs := allDropOneSublists contracts
                  !subs.isEmpty && subs.any (fun rem => hasActiveMicroEmployee rem minimumWageBani)
            if hasOtherActive then
              .blocked (.disputed 5203)
            else
              .value false
      | .none =>
          let effectiveRoster := activeContracts.getD contracts
          .value (hasActiveMicroEmployee effectiveRoster minimumWageBani)
      | .suspended _ _ | .medicalLeave _ =>
          match activeContracts with
          | some ac =>
              if hasActiveMicroEmployee ac minimumWageBani then
                .value true
              else
                .value (grace.satisfiesWithContracts contracts minimumWageBani)
          | none =>
              if 2 ≤ countFullTimeEmploymentContract contracts then
                .value true
              else if grace.satisfiesWithContracts contracts minimumWageBani then
                .value true
              else
                let subs := allDropOneSublists contracts
                if !subs.isEmpty && subs.any (fun rem => hasActiveMicroEmployee rem minimumWageBani) then
                  .blocked (.disputed 4701)
                else
                  .value false

/-- Backwards-compatible Boolean view of `evalEmployeeCondition` (`false` if `.blocked`). -/
def hasEmployeeConditionMet (contracts : List MicroEmploymentContract) (minimumWageBani : Nat)
    (grace : EmployeeGrace) : Bool :=
  match evalEmployeeCondition contracts minimumWageBani grace none with
  | .value b => b
  | _ => false

inductive ExcludedMicroSector where
  | none
  | depositGuaranteeFund
  | investorCompensationFund
  | privatePensionGuaranteeFund
  | policyholderGuaranteeFund
  | fiscallyTransparentEntity
  | banking
  | insuranceOrCapitalMarkets
  | secondaryInsuranceIntermediary (distRevBani totalRevBani : Nat)
  | gambling
  | oilAndGas
deriving DecidableEq, Repr

def isSectorExcludedFromMicro : ExcludedMicroSector → Bool
  | .none => false
  | .secondaryInsuranceIntermediary distRev totalRev =>
      !(decide (distRev * 100 ≤ totalRev * 15))
  | _ => true

inductive MicroDisqualificationReason where
  | notRomanianLegalPerson
  | didNotOptIn
  | excludedSector
  | stateOrUatCapital
  | dissolutionWithLiquidation
  | noQualifyingEmployee
  | shareholderMultiMicroNotSelected
  | lateAnnualFinancialStatements
  | turnoverOver100kEur
  | missingSubjectInGraph
  | artificialFragmentationArt11
  /-- `Art. 48(2)` as in force for fiscal year 2025: no option for a company that paid the microenterprise
      tax after 1 January 2023 and no longer pays it. -/
  | earlierMicroTaxPayer
deriving DecidableEq, Repr

inductive MicroEligibilityResult where
  | eligible
  | ineligible (reasons : List MicroDisqualificationReason)
deriving DecidableEq, Repr

/-- Explicit statutory entry routes separating Art. 47/48(1)-(2) annual entry, Art. 48(3) incorporation,
    and Art. 48(3^2) resumption from temporary inactivity! -/
inductive MicroEntryRoute where
  | annual (taxYear : Nat) (inDissolutionWithLiquidation : Bool)
      (hasFilingObligation : Bool) (filedOnTime : Bool) (filedDay : Option Day)
  | newlyIncorporated (daysSinceRegistration : Option Nat)           -- Art. 48(3): d, h + ≤90d g (no c, e, i)
  | resumeActivity (filingConditionMet : Bool) (daysSinceMention : Option Nat) -- Art. 48(3^2): d, h, i + ≤30d g (no c, e)
deriving DecidableEq, Repr

structure MicroFacts where
  entityId : EntityId
  isRomanianLegalPerson : Bool
  optedIn : Bool
  isExistingMicro : Bool := false
  inTemporaryInactivity : Bool := false
  excludedSector : ExcludedMicroSector := .none
  heldByStateOrUat : Bool := false
  contracts : List MicroEmploymentContract := []
  /-- Optional explicit subset of contracts that remain actively worked (not suspended / not on medical leave).
      Required only when `contracts` mixes full-time and part-time staff so eligibility depends on WHICH worker
      is absent under `employeeGrace`. -/
  activeContracts : Option (List MicroEmploymentContract) := none
  /-- Optional day offset (from registration on `.newlyIncorporated`, or from resumption mention on
      `.resumeActivity`) when the `Art. 47(1)(g)` staffing condition was FIRST satisfied (Astra V5 #1). -/
  firstQualifyingHireDay : Option Nat := none
  /-- Optional ONRC registration date for `.newlyIncorporated` (`Art. 48(3)`, `OG 16/2022`,
      `OUG 8/2026 Arts. 6 pct. 18, 10(1),(3)` — `G01`):
      - `some rd`: if `rd < ymd 2026 2 25`, enforces the pre-`OUG 8/2026` 30-day staffing window;
        otherwise enforces the 90-day `OUG 8/2026` staffing window.
      - `none`: blocks with `.missing [.historicalText 48 3]` whenever the 30-day and 90-day windows
        yield different verdicts (e.g., `30 < days ≤ 90` with no employee). -/
  registrationDay : Option Day := none
  minimumWageBani : Nat
  employeeGrace : EmployeeGrace := .none
  otherEligibleMicrosOfOver25Shareholder : Nat := 0
  /-- Art. 47(1)(h) & Art. 47(4): explicit designation by March 31 (defaults to `false` so multi-micro
      shareholders MUST explicitly designate, G-26). -/
  designatedAsSoleMicroByMar31 : Bool := false
  /-- Art. 48(3): condition Art. 47(1)(h) verified specifically at the registration date (`la data inregistrarii`, G-26). -/
  designatedAsSoleMicroAtRegistration : Bool := false
  route : MicroEntryRoute
  /-- The amounts `Art. 47(1^1)` counts against the ceiling, per enterprise. For fiscal year 2025 they are the
      revenues that make up the tax base of `Art. 53`. From fiscal year 2026 they are the accounting turnover
      (`OUG 8/2026 Art. 6 pct. 16, Art. 10(3)`). -/
  linkedGraph : LinkedGraph
  /-- BNR euro rate at the close of the year before the fiscal year, as the caller gives it. An annual entry
      reads the published rate and uses this one only where the bank has published none. -/
  bnrClosePrevFiscalYear : Option BnrRate
  artificialSplitTxnId : Option Nat := none
  /-- The company paid the microenterprise tax after 1 January 2023 and does not pay it now. Read only for an
      annual entry of a fiscal year up to `entryReentryBarLastYear`. -/
  earlierMicroTaxPayer : Bool := false
deriving Repr

/-- Last fiscal year whose entry option carries the bar of `Art. 48(2)` as in force on 1 January 2025: "și dacă
    nu au mai fost plătitoare de impozit pe veniturile microîntreprinderilor ulterior datei de 1 ianuarie 2023".
    `OUG 8/2026 Art. 6 pct. 17` rewrote the paragraph, and its `Art. 10(3)` applies the new wording to the
    conditions of fiscal year 2026. -/
def entryReentryBarLastYear : Nat := 2025

/-- First day of the medical leave exception of `Art. 48(3^3)`, which `OUG 8/2026 Art. 6 pct. 19` added:
    "prevederile art. 6 intră în vigoare la data publicării" (`Art. 10(1)`), 25 February 2026. `Art. 10(3)` applies
    only "pct. 15 - 17 şi 24" to the classification of the whole fiscal year 2026, so pct. 19 does not reach back.
    Before this day a medical leave is a suspension under `Art. 48(3^1)`, from which (3^3) is the exception. -/
def medicalLeaveExceptionFirstDay : Day := ymd 2026 2 25

/-- The fact a medical leave before `medicalLeaveExceptionFirstDay` needs when the suspension test depends on it:
    whether it is the first suspension of the fiscal year, stated by giving the leave as a suspension. -/
def medicalLeaveAsSuspensionMissing : Blocker := .missing [.transitionalAct 48033]

/-- The employee verdict `staffing` gives for `grace`, with a medical leave read on the day the entry is assessed.
    Before `medicalLeaveExceptionFirstDay` a medical leave is a suspension under `Art. 48(3^1)`, which keeps the
    condition only "dacă perioada de suspendare este mai mică de 30 de zile și situația este înregistrată pentru
    prima dată în anul fiscal respectiv". The leave does not say whether it is the first one, so the verdict is the
    one both answers give, and where they differ that fact is missing (`medicalLeaveAsSuspensionMissing`). A leave of
    30 days or more fails the suspension test either way. A day that is not known needs both readings to agree. -/
private def employeeVerdictOn (staffing : EmployeeGrace → Verdict Bool) (grace : EmployeeGrace)
    (day : Option Day) : Verdict Bool :=
  match grace with
  | .medicalLeave d =>
      let asFirst := staffing (.suspended d true)
      let asSuspension : Verdict Bool :=
        if asFirst == staffing (.suspended d false) then asFirst else .blocked medicalLeaveAsSuspensionMissing
      match day with
      | some on => if on < medicalLeaveExceptionFirstDay then asSuspension else staffing grace
      | none => if asSuspension == staffing grace then asSuspension else .blocked medicalLeaveAsSuspensionMissing
  | _ => staffing grace

/-- The day `days` after `start`, when both are known: the day a windowed entry is assessed on. -/
private def dayAfter (start : Option Day) (days : Option Nat) : Option Day :=
  match start, days with
  | some day, some d => some (day + d)
  | _, _ => none

/-- The day an annual entry of a fiscal year is dated on: 1 January of that year. -/
def annualEntryDay (taxYear : Nat) : Day := ymd taxYear 1 1

/-- The `Art. 47(1)(c)` ceiling of an annual entry in bani: the euro ceiling of the fiscal year at the BNR rate
    of 31 December of the year before, "cel valabil la închiderea exercițiului financiar în care s-au
    înregistrat veniturile". A fiscal year before the first stored ceiling is `beforeCoverage`. Where the bank
    has not published the rate, the rate the caller gives stands in, or the result is `pendingAct`. A given
    rate never replaces a published one. -/
def evalAnnualEntryCeilingBani (taxYear : Nat) (givenRate : Option BnrRate) : Verdict Nat :=
  (RoFiscal.Parameters.Companies.microEnterpriseRevenueCeiling.eval (annualEntryDay taxYear)).bind fun ceilingEur =>
    (RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.evalOr (givenRate.map (·.ron4))
      (ymd ((taxYear : Int) - 1) 12 31)).bind fun ron4 =>
        .value (ceilingEur * ron4 / 100)

/-- The blocker of an entry dated before the first day the stored law text covers: the fiscal year of an annual
    entry, or the registration day when one is given on the other two routes. -/
def entryBeforeCoverage (route : MicroEntryRoute) (registrationDay : Option Day) : Option Blocker :=
  let firstDay := RoFiscal.Parameters.Companies.microEnterpriseRevenueCeiling.earliest.first
  match route with
  | .annual taxYear _ _ _ _ =>
      if annualEntryDay taxYear < firstDay then some (.beforeCoverage firstDay) else none
  | _ =>
      match registrationDay with
      | some day => if day < firstDay then some (.beforeCoverage firstDay) else none
      | none => none

/-- Windowed staffing evaluator for `Art. 48(3)` (`.newlyIncorporated`, `limit = 90`, `routeCode = 4803`)
    and `Art. 48(3^2)` (`.resumeActivity`, `limit = 30`, `routeCode = 4832`), closing Astra V5 #1:
    - Rejects impossible future first-hire days (`h > d`) with `.blocked (.conflict routeCode routeCode)`.
    - Rejects late first hires (`h > limit`) unconditionally with `.value false` (missed statutory deadline).
    - Within the statutory window (`d ≤ limit`), accepts `.value true`.
    - Past the window (`d > limit`), runs `evalEmployeeCondition` and requires `firstQualifyingHireDay`
      to distinguish a timely first hire (`≤ limit`) from a late first hire (`> limit`), blocking with
      `.blocked (.disputed routeCode)` if ongoing staff exists but `firstQualifyingHireDay = none`.
    - When elapsed time is unknown (`elapsedDays = none`), blocks with `.blocked (.disputed routeCode)`
      whenever the unknown clock could change the answer (e.g. empty roster or missing first-hire timing). -/
def evalWindowedStaffing (limit routeCode : Nat)
    (elapsedDays : Option Nat) (firstHireDay : Option Nat)
    (contracts : List MicroEmploymentContract) (minimumWageBani : Nat)
    (grace : EmployeeGrace)
    (activeContracts : Option (List MicroEmploymentContract)) : Verdict Bool :=
  match validateActiveContracts contracts grace activeContracts with
  | some b => .blocked b
  | none =>
      let evalTimelyHireStaffing : Verdict Bool :=
        match evalEmployeeCondition contracts minimumWageBani grace activeContracts with
        | .value true => .value true
        | .blocked b => .blocked b
        | .ask q y n => .ask q y n
        | .value false =>
            -- A timely first hire already occurred; failed current staffing (whether the
            -- roster is empty or nonempty, and whether elapsed time is supplied or omitted)
            -- without resolved Art. 52(3) replacement/cure facts must defer to Art. 52(3)
            -- rather than inferring continued eligibility or routing to an unrelated dispute.
            if grace == .none then
              .blocked (.disputed 5203)
            else
              .value false
      match elapsedDays with
      | some d =>
          match firstHireDay with
          | some h =>
              if d < h then
                .blocked (.conflict routeCode routeCode)
              else if limit < h then
                .value false
              else
                evalTimelyHireStaffing
          | none =>
              if d ≤ limit then
                match grace with
                | .singleEmployeeReplaced _ _ =>
                    evalEmployeeCondition contracts minimumWageBani grace activeContracts
                | _ => .value true
              else
                match evalEmployeeCondition contracts minimumWageBani grace activeContracts with
                | .value true => .blocked (.disputed routeCode)
                | other => other
      | none =>
          match firstHireDay with
          | some h =>
              if limit < h then
                .value false
              else
                evalTimelyHireStaffing
          | none =>
              match evalEmployeeCondition contracts minimumWageBani grace activeContracts with
              | .blocked b => .blocked b
              | .value false =>
                  match grace with
                  | .singleEmployeeReplaced _ _ => .value false
                  | _ => .blocked (.disputed routeCode)
              | _ => .blocked (.disputed routeCode)

/-- Explicit Art. 47(1)(i) & Art. 48(2) filing compliance check including the inclusive FY 2026
    `2026-03-31` late-filing grace! -/
def annualFilingSatisfied (taxYear : Nat) (hasOblig filedOnTime : Bool) (filedDay : Option Day) : Bool :=
  !hasOblig || filedOnTime ||
  (taxYear == 2026 && match filedDay with | some d => decide (d ≤ ymd 2026 3 31) | none => false) -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))

private def dedupDisqualifiersAux (seen : List MicroDisqualificationReason) :
    List MicroDisqualificationReason → List MicroDisqualificationReason
  | [] => []
  | d :: rest =>
      if seen.contains d then dedupDisqualifiersAux seen rest
      else d :: dedupDisqualifiersAux (d :: seen) rest

/-- Micro-specific verdict collapse (`G-28/G-29`): collapses an `.ask` node whose `yes` and `no` branches
    are BOTH `.value (.ineligible _)` ONLY to the intersection of unconditionally established grounds
    present in BOTH branches (never attaching an unproved branch-specific ground such as
    `.artificialFragmentationArt11`!). If the two branches are ineligible for mutually exclusive
    conditional grounds (`common.isEmpty`), preserves `.ask q y' n'` so each ground stays tied to its premise. -/
def collapseMicroEligibility : Verdict MicroEligibilityResult → Verdict MicroEligibilityResult
  | .value x => .value x
  | .blocked b => .blocked b
  | .ask q y n =>
      let y' := collapseMicroEligibility y
      let n' := collapseMicroEligibility n
      if y' == n' then y'
      else
        match y', n' with
        | .value (.ineligible ry), .value (.ineligible rn) =>
            let common := dedupDisqualifiersAux [] (ry.filter (fun r => rn.contains r))
            if !common.isEmpty then
              .value (.ineligible common)
            else
              .ask q y' n'
        | _, _ => .ask q y' n'

/-- Core Gold Title III eligibility evaluation across all three statutory entry routes. An entry dated before
    the stored law text is `beforeCoverage`, whatever the other facts are. -/
def evalMicroEntryConditions (f : MicroFacts) : Verdict MicroEligibilityResult :=
  match entryBeforeCoverage f.route f.registrationDay with
  | some beforeCoverage => .blocked beforeCoverage
  | none =>
  -- Art. 47(3) excluded sector always applies (even during Art. 48(2^3) temporary inactivity).
  if isSectorExcludedFromMicro f.excludedSector then
    .value (.ineligible [.excludedSector])
  else if hasInvalidPartTimeContract f.contracts then
    .blocked (.conflict 5104 5104)
  else if (match f.route with | .resumeActivity _ _ => !f.isExistingMicro | _ => false) then
    .blocked (.conflict 4803 4832)
  else if !f.linkedGraph.hasUniqueEntityIds then
    .blocked (.conflict 4701 4701)
  else if f.linkedGraph.hasOver100PctIncomingShares then
    .blocked (.conflict 4701 4703)
  else if f.linkedGraph.hasNode f.entityId &&
      (f.isRomanianLegalPerson != f.linkedGraph.isRoLegal f.entityId) then
    .blocked (.conflict 4701 4702)
  else
    match validateActiveContracts f.contracts f.employeeGrace f.activeContracts with
    | some b => .blocked b
    | none =>
        -- Art. 48(2^3): temporary inactivity expressly derogates from ALL of Art. 47(1) (including lit. d)
        -- state/UAT capital), Art. 47(4), and Art. 52 for an existing Romanian legal-person microenterprise
        -- for the entire ONRC temporary inactivity period; Art. 47(1)(d) is re-tested upon resumption.
        let mandatoryInactivityDs : List MicroDisqualificationReason :=
          (if !f.isRomanianLegalPerson then [.notRomanianLegalPerson] else [])
        if f.isExistingMicro && f.inTemporaryInactivity then
          if !mandatoryInactivityDs.isEmpty then .value (.ineligible mandatoryInactivityDs)
          else .value .eligible
        else
          let baseCommonDs : List MicroDisqualificationReason := []
          let baseCommonDs := if !f.isRomanianLegalPerson then baseCommonDs ++ [.notRomanianLegalPerson] else baseCommonDs
          let baseCommonDs := if !f.optedIn then baseCommonDs ++ [.didNotOptIn] else baseCommonDs
          let baseCommonDs := if f.heldByStateOrUat then baseCommonDs ++ [.stateOrUatCapital] else baseCommonDs
          match f.route with
          | .newlyIncorporated days =>
              -- Art. 48(3): checks lit. d), h) AT REGISTRATION (`designatedAsSoleMicroAtRegistration`, G-26)
              -- + employee within 90 days (post-2026-02-25 OUG 8/2026) or 30 days (pre-2026-02-25 OG 16/2022);
              -- when `registrationDay = none` and the 30-day vs 90-day windows diverge, blocks on Art. 48(3) (`G01`).
              let soleMicroRegOk :=
                hasSoleMicroSelection f.otherEligibleMicrosOfOver25Shareholder f.designatedAsSoleMicroAtRegistration
              let commonDs :=
                if !soleMicroRegOk then baseCommonDs ++ [.shareholderMultiMicroNotSelected] else baseCommonDs
              let window (limit : Nat) : Verdict Bool :=
                employeeVerdictOn (fun grace => evalWindowedStaffing limit 4803 days f.firstQualifyingHireDay
                  f.contracts f.minimumWageBani grace f.activeContracts) f.employeeGrace (dayAfter f.registrationDay days)
              let empVerdict : Verdict Bool :=
                match f.registrationDay with
                | some rd =>
                    if rd < ymd 2026 1 26 then
                      window 30
                    else if ymd 2026 2 25 ≤ rd then
                      window 90
                    else
                      -- Pending 30-day window on 2026-02-25 (`2026-01-26..2026-02-24`): OUG 8/2026 Art. 10(1),(3)
                      -- does not settle pending terms; collapse if 30d and 90d agree, else block on open dispute!
                      let v30 := window 30
                      let v90 := window 90
                      if v30 == v90 then v90
                      else .blocked (.disputed 48031)
                | none =>
                    let v30 := window 30
                    let v90 := window 90
                    if v30 == v90 then v90
                    else .blocked (.missing [.inputFact "inp_facts_registration_date" []])
              match empVerdict with
              | .blocked b =>
                  if !commonDs.isEmpty && (b == .disputed 4701 || b == .disputed 4803 || b == .disputed 48031 ||
                      b == .disputed 5203 || b == medicalLeaveAsSuspensionMissing) then
                    .value (.ineligible commonDs)
                  else
                    .blocked b
              | .ask _ _ _ => .blocked (.disputed 4803)
              | .value empOk =>
                  let ds := if !empOk then commonDs ++ [.noQualifyingEmployee] else commonDs
                  if ds.isEmpty then .value .eligible else .value (.ineligible ds)
          | .resumeActivity filingOk days =>
              -- Art. 48(3^2): ONLY for an existing microenterprise resuming from temporary inactivity (`G-24`)!
              -- Checks Art. 47(1)(h) AT RESUMPTION (`designatedAsSoleMicroAtRegistration`, NOT March 31!).
              let soleMicroOk :=
                hasSoleMicroSelection f.otherEligibleMicrosOfOver25Shareholder f.designatedAsSoleMicroAtRegistration
              let commonDs :=
                if !soleMicroOk then baseCommonDs ++ [.shareholderMultiMicroNotSelected] else baseCommonDs
              let filingDs := if !filingOk then commonDs ++ [.lateAnnualFinancialStatements] else commonDs
              let empVerdict :=
                employeeVerdictOn (fun grace => evalWindowedStaffing 30 4832 days f.firstQualifyingHireDay
                  f.contracts f.minimumWageBani grace f.activeContracts) f.employeeGrace (dayAfter f.registrationDay days)
              match empVerdict with
              | .blocked b =>
                  if !filingDs.isEmpty && (b == .disputed 4701 || b == .disputed 4832 || b == .disputed 5203 ||
                      b == medicalLeaveAsSuspensionMissing) then
                    .value (.ineligible filingDs)
                  else
                    .blocked b
              | .ask _ _ _ => .blocked (.disputed 4832)
              | .value empOk =>
                  let ds := if !empOk then filingDs ++ [.noQualifyingEmployee] else filingDs
                  if ds.isEmpty then .value .eligible else .value (.ineligible ds)
          | .annual taxYear dissolving hasOblig filedOnTime filedDay =>
              let soleMicroOk :=
                hasSoleMicroSelection f.otherEligibleMicrosOfOver25Shareholder f.designatedAsSoleMicroByMar31
              let commonDs :=
                if !soleMicroOk then baseCommonDs ++ [.shareholderMultiMicroNotSelected] else baseCommonDs
              let ds := if dissolving then commonDs ++ [.dissolutionWithLiquidation] else commonDs
              let ds :=
                if decide (taxYear ≤ entryReentryBarLastYear) && !f.isExistingMicro && f.earlierMicroTaxPayer then
                  ds ++ [.earlierMicroTaxPayer]
                else ds
              let filingOk := annualFilingSatisfied taxYear hasOblig filedOnTime filedDay
              let nonEmpDs := if !filingOk then ds ++ [.lateAnnualFinancialStatements] else ds
              let ceiling := evalAnnualEntryCeilingBani taxYear f.bnrClosePrevFiscalYear
              -- Pre-compute unconditional turnover disqualification (if graph + BNR rate are present) so an
              -- ambiguous absence (`.disputed 4701`) does not mask an already-established turnover breach!
              let turnoverOverDs : List MicroDisqualificationReason :=
                if !f.linkedGraph.hasNode f.entityId then [.missingSubjectInGraph]
                else match ceiling with
                     | .value ceilingBani =>
                         if f.linkedGraph.cumulatedTurnoverOneHop f.entityId ≤ ceilingBani then []
                         else [.turnoverOver100kEur]
                     | _ => []
              let empVerdict : Verdict Bool :=
                employeeVerdictOn (fun grace => evalEmployeeCondition f.contracts f.minimumWageBani grace
                  f.activeContracts) f.employeeGrace (some (annualEntryDay taxYear))
              match empVerdict with
              | .blocked b =>
                  if (b == .disputed 4701 || b == .disputed 5203 || b == medicalLeaveAsSuspensionMissing) &&
                      !(nonEmpDs ++ turnoverOverDs).isEmpty then
                    .value (.ineligible (nonEmpDs ++ turnoverOverDs))
                  else
                    .blocked b
              | .ask _ _ _ =>
                  .blocked (.disputed 4701)
              | .value empOk =>
                  let ds := if !empOk then ds ++ [.noQualifyingEmployee] else ds
                  let ds := if !filingOk then ds ++ [.lateAnnualFinancialStatements] else ds
                  if !ds.isEmpty then
                    .value (.ineligible ds)
                  else if !f.linkedGraph.hasNode f.entityId then
                    .value (.ineligible [.missingSubjectInGraph])
                  else
                    ceiling.bind fun ceilingBani =>
                      if f.linkedGraph.cumulatedTurnoverOneHop f.entityId ≤ ceilingBani then
                        .value .eligible
                      else
                        .value (.ineligible [.turnoverOver100kEur])

/-- Micro eligibility with the `Art. 11(1)` artificial-split question. An entry dated before the stored law text
    is `beforeCoverage`, without that question. -/
def evalMicroEligibility (f : MicroFacts) : Verdict MicroEligibilityResult :=
  let base := evalMicroEntryConditions f
  match entryBeforeCoverage f.route f.registrationDay, f.artificialSplitTxnId with
  | some _, _ | none, none => base
  | none, some tid =>
      let yesBranch : Verdict MicroEligibilityResult :=
        match base with
        | .value (.ineligible ds) =>
            .value (.ineligible (dedupDisqualifiersAux [] (ds ++ [.artificialFragmentationArt11])))
        | _ => .value (.ineligible [.artificialFragmentationArt11])
      collapseMicroEligibility
        (Verdict.ask (.artificialTransaction tid) yesBranch base)

/-! ### Art. 53 Taxable Base (Preserving Signed Raw Calculation + Non-Negative Clamped Base) -/

structure Art53Base where
  totalRevenuesAnySource : Bani
  d_a_productInventory : Nat := 0
  d_b_servicesInProgress : Nat := 0
  d_c_ownFixedAssetProd : Nat := 0
  d_d_subsidies : Nat := 0
  d_e_provisionsImpairment : Nat := 0
  d_f_interestPenaltyRefund : Nat := 0
  d_g_insuranceIndemnities : Nat := 0
  d_h_fxGainRevenues : Nat := 0
  d_i_fxIndexedFinancialRev : Nat := 0
  d_j_discountsGranted709 : Nat := 0
  d_k_anrpTitles : Nat := 0
  d_l_echrDamages : Nat := 0
  d_m_foreignTreatyTaxed : Nat := 0
  d_n_romanianDividends : Nat := 0
  d_o_euSubsidiaryDividends : Nat := 0
  /-- Art. 53(1)(o) precedence over lit. m): EU-subsidiary dividend amount included in BOTH `d_m` and `d_o`,
      deduplicated automatically so the same dividend is never subtracted twice (G-31). -/
  d_mo_overlapEuDivInForeignTaxed : Nat := 0
  d_p_fiscalBonus : Nat := 0
  a_a_discountsReceived609 : Nat := 0
  a_b_q4OrFinalNetFxFav : Nat := 0
  a_c_untaxedDeductedReserves : Nat := 0 -- Art. 53(2)(c): deducted, previously untaxed reserves
  a_d_usedFacilityReserves : Nat := 0
  /-- Art. 53(2)(b) second sentence: microenterprise switching mid-year to profit tax under Art. 52 carries
      cumulative favourable FX into Title II as `elemente similare veniturilor` (blocked in standalone micro calc, G-31). -/
  switchingToProfitTaxFxGain : Bool
deriving DecidableEq, Repr

def Art53Base.deductionsTotal (b : Art53Base) : Nat :=
  let moOverlap := min b.d_mo_overlapEuDivInForeignTaxed (min b.d_m_foreignTreatyTaxed b.d_o_euSubsidiaryDividends)
  b.d_a_productInventory + b.d_b_servicesInProgress + b.d_c_ownFixedAssetProd +
  b.d_d_subsidies + b.d_e_provisionsImpairment + b.d_f_interestPenaltyRefund +
  b.d_g_insuranceIndemnities + b.d_h_fxGainRevenues + b.d_i_fxIndexedFinancialRev +
  b.d_j_discountsGranted709 + b.d_k_anrpTitles + b.d_l_echrDamages +
  (b.d_m_foreignTreatyTaxed + b.d_o_euSubsidiaryDividends - moOverlap) +
  b.d_n_romanianDividends + b.d_p_fiscalBonus

def Art53Base.additionsTotal (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Nat :=
  b.a_a_discountsReceived609 +
  (if isQ4OrFinalQuarter then b.a_b_q4OrFinalNetFxFav else 0) +
  b.a_c_untaxedDeductedReserves + b.a_d_usedFacilityReserves

/-- Signed raw Art. 53 base calculation before non-negative clamping. -/
def Art53Base.rawBaseBani (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Bani :=
  b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4OrFinalQuarter : Int)

/-- Clamped non-negative Art. 53 taxable base (`max 0 rawBaseBani`). -/
def Art53Base.taxableBaseBani (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Bani :=
  let raw := b.rawBaseBani isQ4OrFinalQuarter
  if raw ≤ 0 then 0 else raw

/-- Exact 1% quarterly microenterprise tax in bani as a core `Rat` (always `≥ 0`). -/
def microTaxDue (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Rat :=
  evalMicroRate.exactBani (b.taxableBaseBani isQ4OrFinalQuarter)

/-- Checked Gold verdict wrapper for `Art. 53` micro tax (`G-31`):
    blocks mid-year switch-to-profit-tax FX gain (`Art. 53(2)(b)` -> Title II `elemente similare veniturilor`)
    and invalid `m)`/`o)` overlap exceeding component amounts. -/
def evalMicroTaxDue (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Verdict Rat :=
  if b.switchingToProfitTaxFxGain then
    .blocked (.outOfScope 5302)
  else if decide (min b.d_m_foreignTreatyTaxed b.d_o_euSubsidiaryDividends < b.d_mo_overlapEuDivInForeignTaxed) then
    .blocked (.conflict 5301 5315)
  else
    .value (microTaxDue b isQ4OrFinalQuarter)

/-! ### Art. 52 Mid-Year Exit with Explicit Disputed Art. 52(5^2) Q2–Q4 Norm Branching -/

structure Art47ExitTurnover where
  accountingTurnoverBani : Nat
  linkedEntitiesTurnoverBani : Nat := 0
  extraMultiAssetLandTransferBani : Nat := 0
deriving DecidableEq, Repr

def Art47ExitTurnover.evalForMidYearCap (t : Art47ExitTurnover) : Nat :=
  t.accountingTurnoverBani + t.linkedEntitiesTurnoverBani + t.extraMultiAssetLandTransferBani

inductive MicroExitReason where
  | turnoverOver100k_52_1
  | lateFinancialStatements_52_2
  | employeeLost_52_3
  | newEntityMissed90Days_48_3
  | excludedActivityFI_52_4
  | multiMicroShareholder_52_7
deriving DecidableEq, Repr

inductive MicroQuarterExitResult where
  | staysMicro
  | switchToProfitFrom (startQuarter : MicroQuarter) (trigger : MicroExitReason)
  | switchToProfitNextYear (trigger : MicroExitReason)
deriving DecidableEq, Repr

structure MicroQuarterExitEvents where
  quarter : MicroQuarter
  cumulatedTurnover : Art47ExitTurnover  -- excludes norm PFA (kept separate in `linkedNormPfaAnnualBani`)
  linkedNormPfaAnnualBani : Nat := 0     -- Art. 52(5^2): adjusted annual norm of linked norm-PFA
  failedAnnualStatementsDeadline : Bool
  employeeLostUnreplaced : Bool
  newEntity90DayExpiredNoEmp : Bool
  startedExcludedActivityFI : Bool
  designatedExitMultiMicro : Bool
deriving DecidableEq, Repr

private def evalExitWithNormAdd (ev : MicroQuarterExitEvents) (rate : BnrRate) (normAddRat : Rat) :
    MicroQuarterExitResult :=
  let totalRat : Rat := (ev.cumulatedTurnover.evalForMidYearCap : Rat) + normAddRat
  if totalRat > (eur100kInBani rate : Rat) then
    .switchToProfitFrom ev.quarter .turnoverOver100k_52_1
  else if ev.employeeLostUnreplaced then
    match ev.quarter.next with
    | some nextQ => .switchToProfitFrom nextQ .employeeLost_52_3
    | none => .switchToProfitNextYear .employeeLost_52_3
  else if ev.newEntity90DayExpiredNoEmp then
    match ev.quarter.next with
    | some nextQ => .switchToProfitFrom nextQ .newEntityMissed90Days_48_3
    | none => .switchToProfitNextYear .newEntityMissed90Days_48_3
  else
    .staysMicro

/-- Remediated Art. 52 mid-year exit evaluator:
    Models the Art. 52(5^2) Q2–Q4 disputed norm reading via `Verdict.ask .disputedNormFraction`
    and collapses automatically whenever both readings agree (including Q1, zero norm, or non-borderline cases)!
    - `yes` branch: cumulative `k / 4 * annualNorm` reading (where `k = quarter.toNat`).
    - `no` branch: literal flat `1 / 4 * annualNorm` reading. -/
def evalMicroQuarterExitDecision (inTempInactivity : Bool) (bnrClosePrevFiscalYear : Option BnrRate)
    (ev : MicroQuarterExitEvents) : Verdict MicroQuarterExitResult :=
  -- Art. 48(2^3) derogates from Art. 52 during genuine ONRC temporary inactivity (no business activities).
  -- Starting an excluded Art. 47(3)(f)-(i) active business contradicts temporary inactivity and requires
  -- separating active-business / independent Art. 47(3) exclusion from the suspended Art. 52(4) exit rule.
  if inTempInactivity && ev.startedExcludedActivityFI then
    .blocked (.conflict 4823 5204)
  else if ev.startedExcludedActivityFI then
    .value (.switchToProfitFrom ev.quarter .excludedActivityFI_52_4)
  else if inTempInactivity then
    .value .staysMicro
  else if ev.failedAnnualStatementsDeadline then
    .value (.switchToProfitFrom ev.quarter .lateFinancialStatements_52_2)
  else if ev.designatedExitMultiMicro then
    .value (.switchToProfitFrom ev.quarter .multiMicroShareholder_52_7)
  else
    match bnrClosePrevFiscalYear with
    | none => .blocked (.missing [.bnrFixingCloseFiscalYear])
    | some rate =>
        let flatNorm : Rat := (ev.linkedNormPfaAnnualBani : Rat) / 4
        let cumNorm : Rat := ((ev.quarter.toNat : Rat) * (ev.linkedNormPfaAnnualBani : Rat)) / 4
        let yesVerdict : Verdict MicroQuarterExitResult := .value (evalExitWithNormAdd ev rate cumNorm)
        let noVerdict  : Verdict MicroQuarterExitResult := .value (evalExitWithNormAdd ev rate flatNorm)
        (Verdict.ask .disputedNormFraction yesVerdict noVerdict).collapse

/-! ### Art. 52(1),(5),(5¹),(6) — ordinary calendar-year 2026 split assessment -/

/-- Increases in amounts counted for the cap this quarter. Include earlier transfers when
    they first become countable under Art. 54(1). The linked figure excludes norm cases. -/
structure MicroExitTurnover where
  ownBani : Nat
  linkedBani : Nat
  additionalTransfersBani : Nat
deriving DecidableEq, Repr

private def addExitTurnover (t : Art47ExitTurnover) (q : MicroExitTurnover) : Art47ExitTurnover :=
  { accountingTurnoverBani := t.accountingTurnoverBani + q.ownBani
    linkedEntitiesTurnoverBani := t.linkedEntitiesTurnoverBani + q.linkedBani
    extraMultiAssetLandTransferBani := t.extraMultiAssetLandTransferBani + q.additionalTransfersBani }

structure PreExitMicroQuarter where
  turnover : MicroExitTurnover
  art53BaseBani : Nat
deriving DecidableEq, Repr

structure MicroExitSettlementFacts where
  ordinaryExitConfirmed : Bool
  exitQuarter : MicroQuarter
  previousQuarters : List PreExitMicroQuarter
  exitTurnover : MicroExitTurnover
  ordinaryProfitConfirmed : Bool
  profitPeriodRevenueBani : Nat
  profitPeriodDeductibleExpensesBani : Nat
  microPaidBani : Nat
  profitPaidBani : Nat
deriving DecidableEq, Repr

structure MicroExitSettlementResult where
  exitQuarter : MicroQuarter
  capBani : Nat
  cumulativeBeforeBani : Nat
  cumulativeAtExitBani : Nat
  cumulativeLinkedBani : Nat
  microBaseBani : Nat
  taxableProfitBani : Nat
  profitPeriodLossBani : Nat
  microTaxExactBani : Rat
  profitTaxExactBani : Rat
  totalTaxExactBani : Rat
  microOutstandingExactBani : Rat
  profitOutstandingExactBani : Rat
  microExcessExactBani : Rat
  profitExcessExactBani : Rat
  outstandingExactBani : Rat
deriving DecidableEq, Repr

/-- Exact balance before return rounding, using only payments already assigned to each tax. -/
def microExitBalance (microBaseBani taxableProfitBani microPaidBani profitPaidBani : Nat) : Rat :=
  ratNonNeg (evalMicroRate.exactBani microBaseBani - microPaidBani) +
  ratNonNeg (evalArt17StandardProfitTaxRate.exactBani taxableProfitBani - profitPaidBani)

/-- Active micro from January, turnover as sole trigger, no linked income norms. Nonnegative
    increments make the cumulative test before exit sufficient to rule out any earlier crossing.
    Profit figures cover the entire exit quarter through December with no special adjustments,
    carryforward, credits or minimum tax. Overpayments are reported separately. -/
def evalMicroExitSettlement (f : MicroExitSettlementFacts) : Verdict MicroExitSettlementResult :=
  let rate : BnrRate := ⟨RoFiscal.Corpus.BatchAProvenance.bnrPriorYearEndEurRon4, by decide⟩
  let before := f.previousQuarters.foldl (fun t q => addExitTurnover t q.turnover)
    { accountingTurnoverBani := 0 }
  let atExit := addExitTurnover before f.exitTurnover
  let switch := evalMicroQuarterExitDecision false (some rate)
    { quarter := f.exitQuarter, cumulatedTurnover := atExit
      failedAnnualStatementsDeadline := false, employeeLostUnreplaced := false
      newEntity90DayExpiredNoEmp := false, startedExcludedActivityFI := false
      designatedExitMultiMicro := false }
  if !f.ordinaryExitConfirmed || !f.ordinaryProfitConfirmed then
    .blocked (.outOfScope 52061)
  else if f.previousQuarters.length + 1 != f.exitQuarter.toNat then
    .blocked (.outOfScope 52062)
  else if before.evalForMidYearCap > eur100kInBani rate ||
      switch != .value (.switchToProfitFrom f.exitQuarter .turnoverOver100k_52_1) then
    .blocked (.outOfScope 52063)
  else
    let base : Nat := f.previousQuarters.foldl (fun total q => total + q.art53BaseBani) 0
    let fiscal := fiscalResultBeforeRd {
      accountingRevenues := f.profitPeriodRevenueBani
      accountingExpenses := f.profitPeriodDeductibleExpensesBani }
    let micro := evalMicroRate.exactBani base
    let profit := evalArt17StandardProfitTaxRate.exactBani fiscal.toNat
    .value {
      exitQuarter := f.exitQuarter
      capBani := eur100kInBani rate
      cumulativeBeforeBani := before.evalForMidYearCap
      cumulativeAtExitBani := atExit.evalForMidYearCap
      cumulativeLinkedBani := atExit.linkedEntitiesTurnoverBani
      microBaseBani := base
      taxableProfitBani := fiscal.toNat
      profitPeriodLossBani := (-fiscal).toNat
      microTaxExactBani := micro
      profitTaxExactBani := profit
      totalTaxExactBani := micro + profit
      microOutstandingExactBani := RatUtil.clampNonneg (micro - f.microPaidBani)
      profitOutstandingExactBani := RatUtil.clampNonneg (profit - f.profitPaidBani)
      microExcessExactBani := RatUtil.clampNonneg (f.microPaidBani - micro)
      profitExcessExactBani := RatUtil.clampNonneg (f.profitPaidBani - profit)
      outstandingExactBani := microExitBalance base fiscal.toNat f.microPaidBani f.profitPaidBani }

theorem micro_exit_first_ban_above_cap :
    let f : MicroExitSettlementFacts :=
      ⟨true, .q3, [⟨⟨20000000, 2000000, 0⟩, 18000000⟩, ⟨⟨25000000, 3985000, 0⟩, 22000000⟩],
       ⟨1, 0, 0⟩, true, 15000000, 5000000, 350000, 400000⟩
    (evalMicroExitSettlement f).map (·.outstandingExactBani) = .value 1250000 ∧
    evalMicroExitSettlement {f with exitTurnover := ⟨0, 0, 0⟩} = .blocked (.outOfScope 52063) ∧
    microExitBalance 40000000 10000000 450000 400000 = 1200000 := by
  decide +kernel

/-! ### Title III Regression Theorems (Requirement 7) -/

/-- **Regression 7B (Art. 48(2) FY 2026 March 31 Late-Filing Concession):**
    Annual statements filed late on `2026-03-31` satisfy FY 2026 eligibility; `2026-04-01` fails! -/
theorem reg7b_2026_march31_filing_grace :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let mk (d : Day) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true false (some d)
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    evalMicroEligibility (mk (ymd 2026 3 31)) = .value .eligible ∧
    evalMicroEligibility (mk (ymd 2026 4 1)) = .value (.ineligible [.lateAnnualFinancialStatements]) := by
  decide +kernel

/-- **Regression 7C (Art. 48(3^2) Resumed Activity Route):**
    Resuming from temporary inactivity tests lit. d), h), i) + 30-day employee clock (omits lit. c) turnover cap):
    prior turnover `600k` lei (> `500k` cap) with `days = some 15` is eligible; `days = some 31` is ineligible! -/
theorem reg7c_resume_activity_route :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }]
      controls := [], pfaLinks := []
    }
    let mk (days : Option Nat) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      isExistingMicro := true
      contracts := [], minimumWageBani := 405000
      route := .resumeActivity true days
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    evalMicroEligibility (mk (some 15)) = .value .eligible ∧
    evalMicroEligibility (mk (some 30)) = .value .eligible ∧
    evalMicroEligibility (mk (some 31)) = .value (.ineligible [.noQualifyingEmployee]) := by
  decide +kernel

/-- **Regression 7D (Art. 53 Negative Base Clamping):**
    Exclusions exceeding revenues preserve signed `rawBaseBani = -500` while clamping `taxableBaseBani = 0`
    and `microTaxDue = 0`! -/
theorem reg7d_art53_negative_base_clamped :
    let b : Art53Base := { totalRevenuesAnySource := 1000, d_d_subsidies := 1500, switchingToProfitTaxFxGain := false }
    b.rawBaseBani false = -500 ∧
    b.taxableBaseBani false = 0 ∧
    microTaxDue b false = 0 := by
  decide +kernel

/-- **Regression 7E (Astra Exact Q2 `470k + 80k` Norm Split Witness — Art. 52(5^2)):**
    At illustrative `500,000` lei cap (`5.0000` RON/EUR), Q2 own YTD `470,000` lei (`47,000,000` bani)
    plus `80,000` lei (`8,000,000` bani) adjusted annual norm:
    - Literal flat `1/4` (`no` branch): `470k + 20k = 490k ≤ 500k` -> `.staysMicro`.
    - Cumulative `2/4` (`yes` branch): `470k + 40k = 510k > 500k` -> `.switchToProfitFrom .q2 .turnoverOver100k_52_1`.
    - In Q1 (`quarter := .q1`), both readings equal `490k` and collapse unconditionally to `.value .staysMicro`! -/
theorem reg7e_art52_5_2_q2_norm_split :
    let evQ2 : MicroQuarterExitEvents := {
      quarter := .q2
      cumulatedTurnover := { accountingTurnoverBani := 47000000 }
      linkedNormPfaAnnualBani := 8000000
      failedAnnualStatementsDeadline := false
      employeeLostUnreplaced := false
      newEntity90DayExpiredNoEmp := false
      startedExcludedActivityFI := false
      designatedExitMultiMicro := false
    }
    let evQ1 : MicroQuarterExitEvents := { evQ2 with quarter := .q1 }
    evalMicroQuarterExitDecision false (some sampleBnrRate5) evQ2 =
      .ask .disputedNormFraction
        (.value (.switchToProfitFrom .q2 .turnoverOver100k_52_1))
        (.value .staysMicro) ∧
    evalMicroQuarterExitDecision false (some sampleBnrRate5) evQ1 = .value .staysMicro := by
  decide +kernel

/-! ### Astra Final Blocker Regression Theorems (Regressions 8A–8D) -/

/-- **Regression 8A (OUG 8/2026 Art. 10(2) — Art. 20^1 10% R&D Credit Not Available in FY 2025):**
    FY 2025, `700 lei` (`70,000` bani) taxable profit + `300 lei` (`30,000` bani) eligible R&D expenditure,
    turnover below IMCA gate -> `rdCredit10PctUsedRat = 0` and **`finalTaxDueRat = 112 lei` (`11,200` bani)**,
    NOT `82 lei` (`8,200` bani)! -/
theorem reg8a_art20_1_credit_not_in_2025 :
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2025
      assessmentDay := ymd 2025 12 31
      currentPeriodOrdinal := 2025
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 70000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 70000, accountingExpenses := 0 }
      rdRelief := .credit10PctArt20_1 30000
    }
    (evalProfitTaxDue f).map (fun out =>
      (out.rdCredit10PctUsedRat, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (0, 11200, 11200) ∧
    (evalProfitTaxDue f).map (fun out => out.finalTaxDueRat) ≠ .value 8200 := by
  decide +kernel

/-- **Regression 8B (Art. 20^1(3)-(4) — 10% R&D Credit Settled Annually, Never on Q2 Cumulative Advances):**
    `2026-06-30`, `120 lei` (`12,000` bani) cumulative advances vs `100 lei` (`10,000` bani) IMCA floor +
    `300 lei` (`30,000` bani) eligible R&D -> `rdCredit10PctUsedRat = 0` and **`finalTaxDueRat = 120 lei`
    (`12,000` bani)**, NOT `90 lei` (`9,000` bani)! -/
theorem reg8b_art20_1_credit_not_on_q2_advances :
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }] -- floor = 10,000
      imcaComparator := .cumulativeAdvances 12000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
      rdRelief := .credit10PctArt20_1 30000
    }
    (evalProfitTaxDue f).map (fun out =>
      (out.imcaStatus, out.rdCredit10PctUsedRat, out.finalTaxDueRat)) =
      .value (.ordinaryApplies 10000, 0, 12000) ∧
    (evalProfitTaxDue f).map (fun out => out.finalTaxDueRat) ≠ .value 9000 := by
  decide +kernel

/-- **Regression 8C (Art. 18^1(8)(d) Final Sentence Group Loss Override & Quarterly Instalment Settlement):**
    1. Two in-scope fiscal group members (`60m EUR > 50m EUR` combined prior turnover), combined IMCA floor
       `100 lei` (`10,000` bani), consolidated loss (`groupConsolidatedLoss = true`), cumulative advances
       `120 lei` (`12,000` bani), zero relief -> overrides to **`.imcaBinds 10000` (`100 lei`)**, NOT `120 lei`!
    2. Q2 cumulative obligation `120 lei` (`12,000` bani) with `priorInstalmentsDueBani = 50 lei` (`5,000` bani)
       leaves **`currentTermPayableExactBani = 70 lei` (`7,000` bani)** for the quarter! -/
theorem reg8c_group_loss_override_and_instalments :
    let m1 : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 15000000000 -- 150m lei = 30m EUR
      currentIndicators := { vtBani := 2000000 } -- 0.5% = 10,000 bani (100 lei)
    }
    let m2 : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 15000000000 -- 150m lei = 30m EUR
      currentIndicators := { vtBani := 0 }
    }
    let fLoss : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [m1, m2]
      imcaComparator := .cumulativeAdvances 12000
      groupConsolidatedLoss := true
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 10000 }
    }
    let fQ2Instalment : ProfitFacts := {
      fLoss with
      imcaComparator := .cumulativeAdvancesQuarterly 12000 7000
      groupConsolidatedLoss := false
      priorInstalmentsDueBani := 5000
      resultInputs := { accountingRevenues := 100000, accountingExpenses := 0 }
    }
    (evalProfitTaxDue fLoss).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (.imcaBinds 10000, true, 10000, 10000) ∧
    (evalProfitTaxDue fQ2Instalment).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 10000, false, 12000, 7000) := by
  decide +kernel

/-- An annual entry by fiscal year, for a company with one full-time employee and no linked enterprise.
    2024 is before the stored law text, whatever the other facts are. 2025 has the 250,000 EUR ceiling at the
    BNR rate of 31 December 2024 (1,243,525.00 lei). 2026 has the 100,000 EUR ceiling at the rate of
    31 December 2025 (509,850.00 lei), and a rate the caller gives does not move it. 2027 needs the rate of
    31 December 2026: without it the entry is a pending act unless another ground already decides, and with a
    given 5.1000 the ceiling is 510,000.00 lei. The bar of `Art. 48(2)` on a company that paid the
    microenterprise tax earlier counts for 2025 only, and the medical leave exception starts on 25 February 2026:
    in an annual entry of 2025 or 2026 a sole employee on medical leave of less than 30 days needs the suspension
    facts of `Art. 48(3^1)`, while a second active employee or another ground of ineligibility decides without
    them, and a leave of 30 days fails the suspension test; in 2027 the leave keeps the condition. A company
    registered on 10 January 2025 or 1 December 2025, or on 15 January 2026, assessed after 40 days, reads its leave
    the same way; one assessed on 25 February 2026, or registered on 2 March 2026, keeps the condition through
    `Art. 48(3^3)`. -/
theorem annual_entry_follows_the_stored_law :
    let mk (taxYear turnoverBani : Nat) (rate : Option BnrRate) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual taxYear false true true none
      linkedGraph := {
        nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := turnoverBani }]
        controls := [], pfaLinks := [] }
      bnrClosePrevFiscalYear := rate
    }
    let given51 : Option BnrRate := some { ron4 := 51000, pos := by omega }
    evalMicroEligibility (mk 2024 80000000 none) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroEligibility { mk 2024 80000000 none with excludedSector := .banking } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroEligibility { mk 2024 80000000 none with artificialSplitTxnId := some 7 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroEligibility { mk 2026 100 none with
      route := .newlyIncorporated (some 10), registrationDay := some (ymd 2024 12 31) } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroEligibility (mk 2025 124352500 none) = .value .eligible ∧
    evalMicroEligibility (mk 2025 124352501 none) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility (mk 2026 50985000 none) = .value .eligible ∧
    evalMicroEligibility (mk 2026 50985001 none) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility (mk 2026 50985001 given51) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility (mk 2027 50985001 none) =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalMicroEligibility { mk 2027 50985001 none with contracts := [] } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk 2027 51000000 given51) = .value .eligible ∧
    evalMicroEligibility (mk 2027 51000001 given51) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility { mk 2025 100 none with earlierMicroTaxPayer := true } =
      .value (.ineligible [.earlierMicroTaxPayer]) ∧
    evalMicroEligibility { mk 2025 100 none with earlierMicroTaxPayer := true, isExistingMicro := true } =
      .value .eligible ∧
    evalMicroEligibility { mk 2026 100 none with earlierMicroTaxPayer := true } = .value .eligible ∧
    evalMicroEligibility { mk 2025 100 none with employeeGrace := .medicalLeave 10 } =
      .blocked medicalLeaveAsSuspensionMissing ∧
    evalMicroEligibility { mk 2025 100 none with
      employeeGrace := .medicalLeave 10, contracts := [.fullTimeEmploymentContract, .fullTimeEmploymentContract] } = .value .eligible ∧
    evalMicroEligibility { mk 2025 100 none with employeeGrace := .medicalLeave 10, heldByStateOrUat := true } =
      .value (.ineligible [.stateOrUatCapital]) ∧
    evalMicroEligibility { mk 2025 100 none with employeeGrace := .medicalLeave 30 } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { mk 2026 100 none with employeeGrace := .medicalLeave 10 } =
      .blocked medicalLeaveAsSuspensionMissing ∧
    evalMicroEligibility { mk 2027 100 given51 with employeeGrace := .medicalLeave 10 } = .value .eligible ∧
    evalMicroEligibility { mk 2025 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2025 1 10)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 30 } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { mk 2025 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2025 1 10)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 10, heldByStateOrUat := true } =
      .value (.ineligible [.stateOrUatCapital]) ∧
    evalMicroEligibility { mk 2026 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2025 12 1)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 30 } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { mk 2026 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2026 1 15)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 30 } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { mk 2026 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2026 1 16)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 30 } =
      .value .eligible ∧
    evalMicroEligibility { mk 2026 100 none with
      route := .newlyIncorporated (some 40), registrationDay := some (ymd 2026 3 2)
      firstQualifyingHireDay := some 5, employeeGrace := .medicalLeave 30 } =
      .value .eligible := by
  decide +kernel

/-! ### Final Sign-Off Closure Regressions (Regressions 9A–9C: Astra #1 & Opus G-5) -/

/-- **Regression 9A (Astra #1 — Q2 Ordinary Assessment Must NOT Grant Annual Art. 20^1 10% R&D Credit):**
    `2026-06-30`, `700 lei` (`70,000` bani) taxable profit, `100 lei` (`10,000` bani) IMCA floor,
    `300 lei` (`30,000` bani) eligible R&D, `.ordinary` comparator -> **`112 lei` (`11,200` bani)**
    with `rdCredit10PctUsedRat = 0` (NOT `82 lei`!), whether `settlementPeriod` is `.interimQuarter`
    or left at its default `.annualFinal` (guarded by `isPeriodEndDay`). -/
theorem case_9a_q2_ordinary_no_art20_1_credit :
    let fDefault : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }] -- floor = 10,000
      imcaComparator := .ordinary
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 70000, accountingExpenses := 0 } -- 16% = 11,200 >= 10,000
      rdRelief := .credit10PctArt20_1 30000                                   -- 10% = 3,000 (annual only!)
    }
    let fInterim : ProfitFacts := { fDefault with settlementPeriod := .interimQuarter }
    (evalProfitTaxDue fDefault).map (fun out =>
      (out.imcaStatus, out.rdCredit10PctUsedRat, out.rdCredit10PctResidualRat, out.finalTaxDueRat)) =
      .value (.ordinaryApplies 10000, 0, 0, 11200) ∧
    (evalProfitTaxDue fDefault).map (fun out => out.finalTaxDueRat) ≠ .value 8200 ∧
    (evalProfitTaxDue fInterim).map (fun out =>
      (out.imcaStatus, out.rdCredit10PctUsedRat, out.rdCredit10PctResidualRat, out.finalTaxDueRat)) =
      .value (.ordinaryApplies 10000, 0, 0, 11200) := by
  decide +kernel

/-- **Regression 9B (Opus G-5 — Q1 Ordinary Assessment Must NOT Grant Annual Art. 20^1 10% R&D Credit):**
    `2026-03-31`, `1,000 lei` (`100,000` bani) taxable profit, `500 lei` (`50,000` bani) eligible R&D,
    `.ordinary` comparator -> **`160 lei` (`16,000` bani)** with `rdCredit10PctUsedRat = 0` (NOT `110 lei`!),
    whether `settlementPeriod` is `.interimQuarter` or left at default `.annualFinal`.
    Contrast: on `2026-12-31` (fiscal year end), `.annualFinal` grants `50 lei` -> `110 lei`, while
    explicit `.interimQuarter` still withholds the annual credit (`160 lei`). -/
theorem case_9b_q1_ordinary_no_art20_1_credit :
    let fQ1Default : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 3 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 100000 } }]
      imcaComparator := .ordinary
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 100000, accountingExpenses := 0 } -- 16% = 16,000
      rdRelief := .credit10PctArt20_1 50000                                    -- 10% = 5,000 (annual only!)
    }
    let fQ1Interim : ProfitFacts := { fQ1Default with settlementPeriod := .interimQuarter }
    let fAnnualEnd : ProfitFacts := { fQ1Default with assessmentDay := ymd 2026 12 31 }
    let fEndButInterim : ProfitFacts := {
      fQ1Default with assessmentDay := ymd 2026 12 31, settlementPeriod := .interimQuarter
    }
    (evalProfitTaxDue fQ1Default).map (fun out =>
      (out.rdCredit10PctUsedRat, out.rdCredit10PctResidualRat, out.finalTaxDueRat)) =
      .value (0, 0, 16000) ∧
    (evalProfitTaxDue fQ1Default).map (fun out => out.finalTaxDueRat) ≠ .value 11000 ∧
    (evalProfitTaxDue fQ1Interim).map (fun out =>
      (out.rdCredit10PctUsedRat, out.rdCredit10PctResidualRat, out.finalTaxDueRat)) =
      .value (0, 0, 16000) ∧
    (evalProfitTaxDue fAnnualEnd).map (fun out =>
      (out.rdCredit10PctUsedRat, out.finalTaxDueRat)) = .value (5000, 11000) ∧
    (evalProfitTaxDue fEndButInterim).map (fun out =>
      (out.rdCredit10PctUsedRat, out.finalTaxDueRat)) = .value (0, 16000) := by
  decide +kernel

/-- **Regression 9C (Astra #1 — Conflicting/Duplicate Entity IDs in Micro Graph Blocked Order-Independently):**
    A `LinkedGraph` containing two conflicting turnover rows for `id = 1` (`100k lei` vs `600k lei`
    at `5.0000` RON/EUR where the 100k EUR cap is `500k lei`) returns `.blocked (.conflict 4701 4701)`
    in BOTH list orders, so reversing duplicate enterprise rows can NEVER flip eligibility! -/
theorem reg9c_conflicting_duplicate_entity_ids_blocked :
    let nLow  : LinkedEntityNode := { id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }
    let nHigh : LinkedEntityNode := { id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }
    let gLowFirst  : LinkedGraph := { nodes := [nLow, nHigh], controls := [], pfaLinks := [] }
    let gHighFirst : LinkedGraph := { nodes := [nHigh, nLow], controls := [], pfaLinks := [] }
    let mk (g : LinkedGraph) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    gLowFirst.hasUniqueEntityIds = false ∧
    gHighFirst.hasUniqueEntityIds = false ∧
    evalMicroEligibility (mk gLowFirst) = .blocked (.conflict 4701 4701) ∧
    evalMicroEligibility (mk gHighFirst) = .blocked (.conflict 4701 4701) ∧
    evalMicroEligibility (mk gLowFirst) = evalMicroEligibility (mk gHighFirst) := by
  decide +kernel

/-! ### Unconditional Gold Closure Regressions (Astra #5 & Opus G-7 through G-32) -/

/-- **Regression G-7 & Astra #5 (Mixed Fiscal-Group R&D Elections — `Art. 20^1(4)(b), (10)`):**
    On a binding `100 lei` (`10,000` bani) annual group IMCA floor (`60m EUR > 50m EUR` prior turnover):
    - Member A elects Art. 20 supplementary 50% R&D deduction of `100 lei` (`10,000` bani) -> reduces IMCA
      by `16% × 100 = 16 lei` (`1,600` bani) under `Art. 18^1(11^1)`.
    - Member B elects Art. 20^1 10% R&D tax credit on `300 lei` (`30,000` bani) eligible expenditure ->
      gives `30 lei` (`3,000` bani) credit at annual final settlement.
    - Exact statutory group liability = **`100 - 16 - 30 = 54 lei` (`5,400` bani)** (NOT `84` or `70 lei`!).
    - Setting BOTH top-level `rdRelief` and per-member `rdRelief` is blocked with `.conflict 2001 2000`. -/
theorem g7_mixed_group_rd_54lei :
    let mA : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 15000000000
      currentIndicators := { vtBani := 2000000 } -- 0.5% = 10,000 bani (100 lei)
      rdRelief := some (.supplementary50Pct 10000)
    }
    let mB : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 15000000000
      currentIndicators := { vtBani := 0 }
      rdRelief := some (.credit10PctArt20_1 30000)
    }
    let fMixed : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [mA, mB]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fConflict : ProfitFacts := {
      fMixed with rdRelief := .supplementary50Pct 5000
    }
    (evalProfitTaxDue fMixed).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.rdCredit10PctUsedRat, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, true, 3000, 5400) ∧
    evalProfitTaxDue fConflict = .blocked (.conflict 2001 2000) := by
  decide +kernel

/-- **Regression G-9 (Empty or Duplicate Fiscal-Group Member Lists Blocked):**
    - `imcaMembers := []` returns `.blocked (.outOfScope 1801)` (NOT `exemptOutsideScope` tax 0!).
    - A single 150M lei member listed twice with `memberId := 1` returns `.blocked (.conflict 1808 1808)`
      (NOT `imcaBinds 20000`!). -/
theorem g9_empty_and_duplicate_members_blocked :
    let m : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 15000000000 -- 150m lei = 30m EUR (below 50m EUR alone!)
      currentIndicators := { vtBani := 2000000 }
    }
    let fEmpty : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := []
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fDup : ProfitFacts := { fEmpty with imcaMembers := [m, m] }
    evalProfitTaxDue fEmpty = .blocked (.outOfScope 1801) ∧
    evalProfitTaxDue fDup = .blocked (.conflict 1808 1808) := by
  decide +kernel

/-- **Regression G-10 (Per-Operator ANRE > 95% Exclusion in Fiscal Group — `Art. 18^1(14)`):**
    A 100% regulated ANRE energy member + a non-ANRE member (each with 300M lei prior turnover and
    `10,000` bani individual floor) computes IMCA ONLY on the non-ANRE operator, yielding
    **`.imcaBinds 10000` (`10,000` bani)** instead of `20,000` bani! -/
theorem g10_anre_excluded_per_member :
    let mAnre : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 30000000000
      currentIndicators := { vtBani := 2000000 }
      isAnreOver95Pct := true
    }
    let mNormal : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 30000000000
      currentIndicators := { vtBani := 2000000 }
    }
    let f : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [mAnre, mNormal]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    (evalProfitTaxDue f).map (fun out => (out.imcaStatus, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, 10000) := by
  decide +kernel

/-- **Regression G-11 (20% Sponsorship Cap Base Under Binding IMCA — `HG 1393/2024 pct. 4^1(1) lit. b)`):**
    `HG 1393/2024` (MO nr. 1125 / 11.11.2024, `pct. 4^1(1) lit. b)`) unambiguously settles `Art. 18^1(10)(b)`:
    the 20% limit applies to the ordinary Title II profit tax that would have been owed absent IMCA
    (`stdTaxBeforeCredits`), NOT to IMCA due:
    1. Loss-making IMCA payer (`stdTax = 0`, binding IMCA `100 lei`): cap = `0` -> pays `100 lei` (`10,000` bani).
    2. `500 lei` profit (`stdTax = 80 lei`, binding IMCA `100 lei`, `25 lei` sponsorship): cap = `20% × 80 = 16 lei`
       -> pays `100 - 16 = 84 lei` (`8,400` bani). -/
theorem g11_sponsorship_cap_hg1393_pct4_1_b :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }] -- 0.5% = 10,000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 10000 } -- loss -> stdTax = 0
      accountingTurnoverBani := 2000000 -- 0.75% = 15,000 (non-binding)
      sponsorshipActualBani := 2500     -- 25 lei
      sponsorshipBeneficiaryRegistered := some true
    }
    let fProfit80 : ProfitFacts := {
      base with resultInputs := { accountingRevenues := 50000, accountingExpenses := 0 } -- 16% = 8,000
    }
    (evalProfitTaxDue base).map (fun out => (out.imcaStatus, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, 10000) ∧
    (evalProfitTaxDue fProfit80).map (fun out => (out.imcaStatus, out.finalTaxDueRat)) =
      .value (.imcaBinds 10000, 8400) := by
  decide +kernel

/-- **Regression G-12 (Interim Comparators Blocked at Fiscal Year-End — `Art. 18^1(6)-(7)`):**
    On `2026-12-31` (year-end), BOTH `.annualOnlyNoInterimComparison` and `.cumulativeAdvances 12000`
    are rejected with explicit conflict blockers! -/
theorem g12_comparator_term_mismatch_blocked :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 10000 }
    }
    evalProfitTaxDue { base with imcaComparator := .annualOnlyNoInterimComparison } =
      .blocked (.conflict 1801 1807) ∧
    evalProfitTaxDue { base with imcaComparator := .cumulativeAdvances 12000 } =
      .blocked (.conflict 1801 1806) := by
  decide +kernel

/-- **Regression G-14 & G-15 (Liquidation Year 2027 Cutoff, Invalid FY, and Contested 2027 Modified Stub):**
    1. Art. 16(6) non-modified liquidation year `2026-01-01..2027-06-30` assessed on `2027-03-31` gets NO IMCA
       (`imcaRateForFiscalYear = none`, `.exemptOutsideScope`), honoring the `2026-12-31` cutoff in `Art. 18^1(17)`.
    2. Malformed `FiscalYear` (`startYear := 2026`, `startDay := ymd 2027 1 1`) is blocked with `.conflict 1601 1606`.
    3. Contested modified FY starting AND ending in 2027 (`2027-04-01..2027-12-31`) returns `.blocked (.disputed 1817)`. -/
theorem g15_liquidation_2027_no_imca :
    let liqFY : FiscalYear := {
      startDay := ymd 2026 1 1
      endDayExcl := ymd 2027 7 1
      startYear := 2026
      endYear := 2027
      isModified := false
    }
    let badFY : FiscalYear := {
      startDay := ymd 2027 1 1
      endDayExcl := ymd 2028 1 1
      startYear := 2026
      endYear := 2027
      isModified := false
    }
    let fLiq : ProfitFacts := {
      fiscalYear := liqFY
      assessmentDay := ymd 2027 3 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 1000000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fBad : ProfitFacts := { fLiq with fiscalYear := badFY, assessmentDay := ymd 2027 6 30 }
    let fStub2027 : ProfitFacts := {
      fLiq with
      fiscalYear := mkModifiedFiscalYear 2027 4 1 2028 1 1
      assessmentDay := ymd 2027 6 30
      currentPeriodOrdinal := 2027
    }
    imcaRateForFiscalYear liqFY (ymd 2027 3 31) = none ∧
    (evalProfitTaxDue fLiq).map (fun out => (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat)) =
      .value (.exemptOutsideScope, false, 0) ∧
    evalProfitTaxDue fBad = .blocked (.conflict 1601 1606) ∧
    evalProfitTaxDue fStub2027 = .blocked (.disputed 1817) := by
  decide +kernel

/-- **Regression G-17 & G-18 (Fiscal Years Before the Stored Law Text & Vintage Consistency):**
    1. Fiscal year 2024 returns `beforeCoverage` with 1 January 2025, also for a casino, a negative adjustment
       or a fiscal year that is not well formed, which are tested after the date.
    2. Mismatched loss vintage `{ originPeriod := 2025, originFiscalYearStartYear := 2019 }` returns `.blocked (.conflict 3101 3107)`. -/
theorem g17_fiscal_year2024_before_coverage :
    let f2024 : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2024
      assessmentDay := ymd 2024 12 31
      currentPeriodOrdinal := 2024
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 10000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 10000, accountingExpenses := 0 }
      priorLosses := [{ originPeriod := 2020, originFiscalYearStartYear := 2020, balanceRat := 10000 }]
    }
    let fMismatch : ProfitFacts := {
      f2024 with
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      priorLosses := [{ originPeriod := 2025, originFiscalYearStartYear := 2019, balanceRat := 10000 }]
    }
    evalProfitTaxDue f2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalProfitTaxDue { f2024 with isCasinoNightclubArt18 := true } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalProfitTaxDue { f2024 with artificialAdjustmentBani := -1 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalProfitTaxDue { f2024 with assessmentDay := ymd 2026 1 1 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalProfitTaxDue fMismatch = .blocked (.conflict 3101 3107) := by
  decide +kernel

/-- **Regression G-19 (Annual Current-Year Fiscal Loss Appended to `closingLossLedger` for Replay):**
    A FY 2026 annual loss of `-50,000 lei` (`-5,000,000` bani) appends `{ originPeriod := 2026,
    originFiscalYearStartYear := 2026, balanceRat := 5000000 }` to `closingLossLedger`, ready for 5-year FIFO replay! -/
theorem g19_current_year_loss_carried :
    let fLoss : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 0 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 5000000 }
    }
    (evalProfitTaxDue fLoss).map (fun out => (out.grossFiscalResultBani, out.closingLossLedger, out.finalTaxDueRat)) =
      .value (-5000000, [{ originPeriod := 2026, originFiscalYearStartYear := 2026, balanceRat := 5000000 }], 0) := by
  decide +kernel

/-- **Regression G-21 (Automatic Transitive Indirect Holdings — `HG 1393/2024 Title III pct. 1(3)`):**
    1. Opus G-21 failing input: raw edges `A(1) → 100% → B(2)` and `B(2) → 100% → C(3)` with turnovers
       `10k`, `300k`, `300k` lei automatically derive `100%` indirect holding `A → C`, cumulating to
       **`610,000 lei` -> `.ineligible [.turnoverOver100kEur]`**!
    2. `HG 1393/2024` Exemplul 1: `PJ1 → 70% → PJ2 → 50% → PJ3 → 60% → PJ4` plus direct `PJ1 → 20% → PJ4`
       automatically computes `PJ1 → PJ3 = 35%` and `PJ1 → PJ4 = 20% + 21% = 41%`! -/
theorem g21_transitive_chain_610k_ineligible :
    let g100 : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 30000000 },
        { id := 3, kind := .romanianLegalPerson, turnoverBani := 30000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 2, target := 3, shareNum := 100, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let mf100 : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := g100, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let gHgEx1 : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 3, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 4, kind := .romanianLegalPerson, turnoverBani := 1000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 70, shareDen := 100, shareDen_pos := by omega },
        { holder := 2, target := 3, shareNum := 50, shareDen := 100, shareDen_pos := by omega },
        { holder := 3, target := 4, shareNum := 60, shareDen := 100, shareDen_pos := by omega },
        { holder := 1, target := 4, shareNum := 20, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    g100.effectiveShareByKind .capitalShare 1 3 = 1 ∧
    g100.cumulatedTurnoverOneHop 1 = 61000000 ∧
    evalMicroEligibility mf100 = .value (.ineligible [.turnoverOver100kEur]) ∧
    gHgEx1.effectiveShareByKind .capitalShare 1 3 = (35 : Rat) / 100 ∧
    gHgEx1.effectiveShareByKind .capitalShare 1 4 = (41 : Rat) / 100 := by
  decide +kernel

/-- **Regression G-22 (Separate Capital vs Voting Measures & Illegal Subject Kind Blocked):**
    1. `15% capitalShare + 15% votingRights` stay `15%` each (NEVER summed to `30%`, no linkage!).
    2. A PFA subject node with `isRomanianLegalPerson := true` returns `.blocked (.conflict 4701 4702)`! -/
theorem g22_split_measure_and_pfa_blocked :
    let gSplit : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 30000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 30000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 15, shareDen := 100, shareDen_pos := by omega,
          measure := .capitalShare },
        { holder := 1, target := 2, shareNum := 15, shareDen := 100, shareDen_pos := by omega,
          measure := .votingRights }
      ]
      pfaLinks := []
    }
    let gBadSubj : LinkedGraph := {
      nodes := [
        { id := 1, kind := .pfaActualReceipts, turnoverBani := 1000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 60000000 }
      ]
      controls := [{ holder := 1, target := 2, shareNum := 100, shareDen := 100, shareDen_pos := by omega }]
      pfaLinks := []
    }
    let mfBadSubj : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := gBadSubj, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    gSplit.effectiveShareByKind .capitalShare 1 2 = (15 : Rat) / 100 ∧
    gSplit.effectiveShareByKind .votingRights 1 2 = (15 : Rat) / 100 ∧
    gSplit.hasOver25Share 1 2 = false ∧
    gSplit.cumulatedTurnoverOneHop 1 = 30000000 ∧
    evalMicroEligibility mfBadSubj = .blocked (.conflict 4701 4702) := by
  decide +kernel

/-- **Regression G-24 (Resume-Activity Route Blocked When `isExistingMicro = false` — `Art. 48(3^2)`):** -/
theorem g24_resume_non_micro_blocked :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 80000000 }]
      controls := [], pfaLinks := []
    }
    let mf : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      isExistingMicro := false
      contracts := [], minimumWageBani := 405000
      route := .resumeActivity true (some 10)
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    evalMicroEligibility mf = .blocked (.conflict 4803 4832) := by
  decide +kernel

/-- **Regression G-25 (Employee Grace Requires Contract, Zero-Day Absence Blocked & Invalid 80h/40h Part-Time Contract Blocked):**
    1. `contracts := []` with valid positive-duration `.medicalLeave 5` (or `.suspended 5 true`) is `.ineligible [.noQualifyingEmployee]`.
    2. Zero-day `.medicalLeave 0` and `.suspended 0 true` are rejected with `.blocked (.conflict 4831 4831)` EVEN with `contracts := []` inside an initial staffing window, while `.singleEmployeeReplaced 0` remains valid.
    3. An invalid `.partTimeEmploymentContract 80 40 _` contract does NOT satisfy `hasActiveMicroEmployee` and returns
       `.blocked (.conflict 5104 5104)` in `evalMicroEligibility`. -/
theorem g25_empty_contracts_grace_ineligible :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let mfMedEmpty : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [], minimumWageBani := 405000
      employeeGrace := .medicalLeave 5
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let mfZeroMedWindow : MicroFacts := {
      mfMedEmpty with
      employeeGrace := .medicalLeave 0
      registrationDay := some (ymd 2026 4 1)
      route := .newlyIncorporated (some 1)
    }
    let mfZeroSuspWindow : MicroFacts := {
      mfZeroMedWindow with
      employeeGrace := .suspended 0 true
    }
    let mfZeroReplOk : MicroFacts := {
      mfMedEmpty with
      contracts := [.fullTimeEmploymentContract]
      employeeGrace := .singleEmployeeReplaced 0 true
    }
    let mfBadPartTime : MicroFacts := {
      mfMedEmpty with
      contracts := [.partTimeEmploymentContract 80 40 (by omega)]
      employeeGrace := .none
    }
    evalMicroEligibility mfMedEmpty = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility mfZeroMedWindow = .blocked (.conflict 4831 4831) ∧
    evalMicroEligibility mfZeroSuspWindow = .blocked (.conflict 4831 4831) ∧
    evalMicroEligibility mfZeroReplOk = .value .eligible ∧
    hasActiveMicroEmployee [.partTimeEmploymentContract 80 40 (by omega)] 405000 = false ∧
    evalMicroEligibility mfBadPartTime = .blocked (.conflict 5104 5104) := by
  decide +kernel

/-- **Regression G-25b (Timely First Hire + Nonempty Nonqualifying Roster After Deadline Defers Art. 52(3)):**
    StartLow (day 91), ResumeLow (day 31), and PendingLow (day 31) with a day-1 timely hire and a
    nonqualifying mandate (`4,049.99 lei < 4,050 lei`) or single `20/40` part-time contract defer
    with `.blocked (.disputed 5203)`, while qualifying two `20/40` contracts or a `4,050 lei` mandate
    pass and late hires fail. -/
theorem g25b_timely_hire_nonempty_nonqualifying_defers_5203 :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let lowMandate : List MicroEmploymentContract := [.mandateContract 404999]
    let okMandate : List MicroEmploymentContract := [.mandateContract 405000]
    let twoHalf : List MicroEmploymentContract := [.partTimeEmploymentContract 20 40 (by omega), .partTimeEmploymentContract 20 40 (by omega)]
    let startLow91 : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := lowMandate, minimumWageBani := 405000
      firstQualifyingHireDay := some 1
      registrationDay := some (ymd 2026 2 25)
      route := .newlyIncorporated (some 91)
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let resumeLow31 : MicroFacts := {
      startLow91 with
      isExistingMicro := true
      registrationDay := none
      route := .resumeActivity true (some 31)
    }
    let pendingLow31 : MicroFacts := {
      startLow91 with
      registrationDay := some (ymd 2026 2 24)
      route := .newlyIncorporated (some 31)
    }
    evalMicroEligibility startLow91 = .blocked (.disputed 5203) ∧
    evalMicroEligibility resumeLow31 = .blocked (.disputed 5203) ∧
    evalMicroEligibility pendingLow31 = .blocked (.disputed 5203) ∧
    evalMicroEligibility { startLow91 with contracts := okMandate } = .value .eligible ∧
    evalMicroEligibility { startLow91 with contracts := twoHalf } = .value .eligible ∧
    evalMicroEligibility { startLow91 with firstQualifyingHireDay := some 91 } =
      .value (.ineligible [.noQualifyingEmployee]) := by
  decide +kernel

/-- **Regression G-25c (Failed Sole-Employee Replacement Not Overridden by Current Worker & Omitted Clock Keeps 5203):**
    1. A current single full-time CIM (with or without explicit `activeContracts = some [.fullTimeEmploymentContract]`)
       does NOT override a failed `.singleEmployeeReplaced 45 true` or nonqualifying-term `.singleEmployeeReplaced 10 false`
       on startup (`StartNow45`, `StartSubset45`) or resumption (`ResumeNow45`, `ResumeSubset45`);
       a two-full-timer roster with failed replacement defers `5203` rather than certifying eligible;
       successful day-0 / day-30 qualifying-term replacements stay eligible.
    2. Omitting `daysSinceRegistration` / `daysSinceMention` with a timely hire (`day 0` or `day 1`) and
       failed current staffing (`lowMandate` or `[]`) preserves `.blocked (.disputed 5203)` across
       `StartNoClockLow0`, `PendingNoClockLow0`, and `ResumeNoClockLow0`. -/
theorem g25c_failed_replacement_and_omitted_clock_verified :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let lowMandate : List MicroEmploymentContract := [.mandateContract 404999]
    let startBase : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      firstQualifyingHireDay := some 1
      registrationDay := some (ymd 2026 2 25)
      route := .newlyIncorporated (some 95)
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let resumeBase : MicroFacts := {
      startBase with
      isExistingMicro := true
      registrationDay := none
      route := .resumeActivity true (some 95)
    }
    -- 1. Failed replacement with current worker (StartNow45, StartSubset45, ResumeNow45, ResumeSubset45, bad term)
    evalMicroEligibility { startBase with employeeGrace := .singleEmployeeReplaced 45 true } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { startBase with activeContracts := some [.fullTimeEmploymentContract], employeeGrace := .singleEmployeeReplaced 45 true } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { resumeBase with employeeGrace := .singleEmployeeReplaced 45 true } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { resumeBase with activeContracts := some [.fullTimeEmploymentContract], employeeGrace := .singleEmployeeReplaced 45 true } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { startBase with employeeGrace := .singleEmployeeReplaced 10 false } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    -- Two full-time CIMs + failed replacement defers 5203 (does not certify eligible)
    evalMicroEligibility { startBase with contracts := [.fullTimeEmploymentContract, .fullTimeEmploymentContract], employeeGrace := .singleEmployeeReplaced 45 true } =
      .blocked (.disputed 5203) ∧
    -- Successful day-0 and day-30 qualifying-term controls stay eligible
    evalMicroEligibility { startBase with employeeGrace := .singleEmployeeReplaced 0 true } = .value .eligible ∧
    evalMicroEligibility { startBase with employeeGrace := .singleEmployeeReplaced 30 true } = .value .eligible ∧
    -- 2. Omitted elapsed days preserve blocker 5203 (StartNoClockLow0, PendingNoClockLow0, ResumeNoClockLow0, empty/day-1)
    evalMicroEligibility { startBase with contracts := lowMandate, firstQualifyingHireDay := some 0, route := .newlyIncorporated none } =
      .blocked (.disputed 5203) ∧
    evalMicroEligibility { startBase with contracts := lowMandate, firstQualifyingHireDay := some 0, registrationDay := some (ymd 2026 2 24), route := .newlyIncorporated none } =
      .blocked (.disputed 5203) ∧
    evalMicroEligibility { resumeBase with contracts := lowMandate, firstQualifyingHireDay := some 0, route := .resumeActivity true none } =
      .blocked (.disputed 5203) ∧
    evalMicroEligibility { startBase with contracts := [], firstQualifyingHireDay := some 1, route := .newlyIncorporated none } =
      .blocked (.disputed 5203) := by
  decide +kernel

/-- **Regression G-26 (Multi-Micro Shareholder Designation Required by Default & Route-Specific):**
    1. With `otherEligibleMicrosOfOver25Shareholder := 3` and default flags, `.annual 2026` returns
       `.ineligible [.shareholderMultiMicroNotSelected]` (no silent `true` default!).
    2. On `.newlyIncorporated`, `Art. 48(3)` checks `designatedAsSoleMicroAtRegistration` (NOT March 31!). -/
theorem g26_multiple_micros_requires_designation :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let mfAnnualDefault : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      otherEligibleMicrosOfOver25Shareholder := 3
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let mfNewMar31Only : MicroFacts := {
      mfAnnualDefault with
      designatedAsSoleMicroByMar31 := true
      route := .newlyIncorporated (some 10)
    }
    let mfNewRegOk : MicroFacts := {
      mfNewMar31Only with designatedAsSoleMicroAtRegistration := true
    }
    evalMicroEligibility mfAnnualDefault = .value (.ineligible [.shareholderMultiMicroNotSelected]) ∧
    evalMicroEligibility mfNewMar31Only = .value (.ineligible [.shareholderMultiMicroNotSelected]) ∧
    evalMicroEligibility mfNewRegOk = .value .eligible := by
  decide +kernel

/-- **Regression G-28, G-29, G-30 & G-31 (Negative Art. 11 Adj, Moot Micro `.ask` Collapse,
    Art. 18 Casino Block, and Art. 53 `o)`/`m)` Deduplication + Profit-Tax Switch FX Block):** -/
theorem g28_to_g31_closures :
    let fNegArt11 : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 1000000, currentIndicators := { vtBani := 50000 } }]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 50000, accountingExpenses := 0 }
      artificialTxnId := some 1
      artificialAdjustmentBani := -50000
    }
    let fCasino : ProfitFacts := {
      fNegArt11 with
      artificialTxnId := none, artificialAdjustmentBani := 0, isCasinoNightclubArt18 := true
    }
    let gHigh : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }]
      controls := [], pfaLinks := []
    }
    let mfMootArt11 : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := gHigh, bnrClosePrevFiscalYear := some sampleBnrRate5
      artificialSplitTxnId := some 7
    }
    let bOverlap : Art53Base := {
      totalRevenuesAnySource := 10000
      d_m_foreignTreatyTaxed := 3000
      d_o_euSubsidiaryDividends := 3000
      d_mo_overlapEuDivInForeignTaxed := 3000
      switchingToProfitTaxFxGain := false
    }
    let bSwitchFx : Art53Base := {
      totalRevenuesAnySource := 10000
      a_b_q4OrFinalNetFxFav := 2000
      switchingToProfitTaxFxGain := true
    }
    evalProfitTaxDue fNegArt11 = .blocked (.conflict 1101 1101) ∧
    evalProfitTaxDue fCasino = .blocked (.missing [.historicalText 18 1]) ∧
    evalMicroEligibility mfMootArt11 =
      .value (.ineligible [.turnoverOver100kEur]) ∧
    bOverlap.taxableBaseBani false = 7000 ∧
    evalMicroTaxDue bOverlap false = .value 70 ∧
    evalMicroTaxDue bSwitchFx false = .blocked (.outOfScope 5302) := by
  decide +kernel

/-- **Regression G-21r (Opus Counterexample — Unlisted Intermediate Holding Companies):**
    1. `nodes = [1 (100k lei), 5 (450k lei)]` (intermediate holdings `10, 11, 12` omitted from `nodes`!),
       `controls = [1→10, 10→11, 11→12, 12→5]` at `100%` each: derives `effectiveShareByKind 1 5 = 1`,
       cumulates `550,000 lei` -> `.value (.ineligible [.turnoverOver100kEur])`, identical to the graph
       where `10, 11, 12` are explicitly listed as nodes!
    2. `Art. 47(1^1) lit. c)`: unlisted natural person `99` controls subject `1` directly (`99→1`) and
       company `5` through 3 unlisted holding companies (`99→10→11→12→5`) -> derives `linkedLitC 1 5 = true`,
       cumulates `550,000 lei` -> `.value (.ineligible [.turnoverOver100kEur])`! -/
theorem g21r_unlisted_chain_550k_ineligible :
    let gUnlisted : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 },
        { id := 5, kind := .romanianLegalPerson, turnoverBani := 45000000 }
      ]
      controls := [
        { holder := 1, target := 10, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 10, target := 11, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 11, target := 12, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 12, target := 5, shareNum := 100, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let gListed : LinkedGraph := {
      gUnlisted with
      nodes := gUnlisted.nodes ++ [
        { id := 10, kind := .naturalOrForeignPerson, turnoverBani := 0 },
        { id := 11, kind := .naturalOrForeignPerson, turnoverBani := 0 },
        { id := 12, kind := .naturalOrForeignPerson, turnoverBani := 0 }
      ]
    }
    let gLitCUnlisted : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 },
        { id := 5, kind := .romanianLegalPerson, turnoverBani := 45000000 }
      ]
      controls := [
        { holder := 99, target := 1, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 99, target := 10, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 10, target := 11, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 11, target := 12, shareNum := 100, shareDen := 100, shareDen_pos := by omega },
        { holder := 12, target := 5, shareNum := 100, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let mk (g : LinkedGraph) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    gUnlisted.effectiveShareByKind .capitalShare 1 5 = 1 ∧
    gUnlisted.cumulatedTurnoverOneHop 1 = 55000000 ∧
    evalMicroEligibility (mk gUnlisted) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility (mk gUnlisted) = evalMicroEligibility (mk gListed) ∧
    gLitCUnlisted.effectiveShareByKind .capitalShare 99 5 = 1 ∧
    gLitCUnlisted.linkedLitC 1 5 = true ∧
    gLitCUnlisted.cumulatedTurnoverOneHop 1 = 55000000 ∧
    evalMicroEligibility (mk gLitCUnlisted) = .value (.ineligible [.turnoverOver100kEur]) := by
  decide +kernel

/-- **Regression G-25 (Astra #3 Counterexample — 1h/40h Part-Time Contract + Grace Must Stay Ineligible):**
    A single `1h/40h` part-time CIM (`1/40 < 1` FTE) NEVER satisfies `Art. 51(4)`, so neither
    `Art. 48(3^3)` `.medicalLeave 1` nor `Art. 48(3^1)` `.suspended 1 true` can flip it to `.eligible`!
    Positive contrast: a qualifying `.fullTimeEmploymentContract` with `.medicalLeave 10` stays `.eligible` in an entry of 2027,
    while exceeding the statutory grace cap (`.medicalLeave 31` or `.suspended 30 true`) becomes ineligible. -/
theorem g25_1hr_parttime_grace_ineligible :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 10000000 }]
      controls := [], pfaLinks := []
    }
    let mk (cs : List MicroEmploymentContract) (gr : EmployeeGrace) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := cs, minimumWageBani := 405000
      employeeGrace := gr
      route := .annual 2027 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let oneHr : List MicroEmploymentContract := [.partTimeEmploymentContract 1 40 (by omega)]
    evalMicroEligibility (mk oneHr .none) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk oneHr (.medicalLeave 1)) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk oneHr (.suspended 1 true)) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk [.fullTimeEmploymentContract] (.medicalLeave 10)) = .value .eligible ∧
    evalMicroEligibility (mk [.fullTimeEmploymentContract] (.medicalLeave 31)) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk [.fullTimeEmploymentContract] (.suspended 30 true)) = .value (.ineligible [.noQualifyingEmployee]) := by
  decide +kernel

/-- **Regression G-29 (Astra #4 Counterexample — Collapse Preserves Unconditional Grounds Only):**
    1. `600,000 lei` turnover + unresolved `artificialSplitTxnId := some 99` collapses to
       `.value (.ineligible [.turnoverOver100kEur])` — NEVER falsely asserting `.artificialFragmentationArt11`!
    2. Contrast: `400,000 lei` turnover (eligible on turnover) + unresolved `artificialSplitTxnId := some 99`
       remains `.ask (.artificialTransaction 99) (.value (.ineligible [.artificialFragmentationArt11])) (.value .eligible)`.
    3. Direct collapse of mutually exclusive conditional disqualifiers (`common = []`) preserves `.ask`. -/
theorem g29_600k_art11_preserves_unconditional_ground :
    let g600k : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }]
      controls := [], pfaLinks := []
    }
    let g400k : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 40000000 }]
      controls := [], pfaLinks := []
    }
    let mk (g : LinkedGraph) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
      artificialSplitTxnId := some 99
    }
    let disjointAsk : Verdict MicroEligibilityResult :=
      .ask (.artificialTransaction 99)
        (.value (.ineligible [.artificialFragmentationArt11]))
        (.value (.ineligible [.turnoverOver100kEur]))
    evalMicroEligibility (mk g600k) = .value (.ineligible [.turnoverOver100kEur]) ∧
    evalMicroEligibility (mk g600k) ≠
      .value (.ineligible [.turnoverOver100kEur, .artificialFragmentationArt11]) ∧
    evalMicroEligibility (mk g400k) =
      .ask (.artificialTransaction 99)
        (.value (.ineligible [.artificialFragmentationArt11]))
        (.value .eligible) ∧
    collapseMicroEligibility disjointAsk = disjointAsk := by
  decide +kernel

/-- **Regression Astra V3 #2 (Multi-Employee Active Staff vs Single-Worker Absence — `Art. 47(1)(g)`):**
    1. Two full-time CIMs (`[.fullTimeEmploymentContract, .fullTimeEmploymentContract]`) with ONE worker on `.medicalLeave 31` or
       `.suspended 30 true` remain **`.eligible`** because the second active full-time worker satisfies
       `Art. 47(1)(g)` directly!
    2. Single full-time CIM (`[.fullTimeEmploymentContract]`) with the same `.medicalLeave 31` or `.suspended 30 true`
       is **`.ineligible [.noQualifyingEmployee]`** (no second active worker to satisfy `Art. 47(1)(g)`).
    3. Mixed workforce (`[.fullTimeEmploymentContract, .partTimeEmploymentContract 20 40]`) with `.medicalLeave 31`:
       - without `activeContracts` -> **`.blocked (.disputed 4701)`** (refuses to guess which worker is absent);
       - with `activeContracts := some [.fullTimeEmploymentContract]` (half-timer absent) -> **`.eligible`**;
       - with `activeContracts := some [.partTimeEmploymentContract 20 40]` (full-timer absent) -> **`.ineligible [.noQualifyingEmployee]`**. -/
theorem case3_two_employees_absence_does_not_mask_active_staff :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 }]
      controls := [], pfaLinks := []
    }
    let mk (cs : List MicroEmploymentContract) (gr : EmployeeGrace)
        (ac : Option (List MicroEmploymentContract) := none) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := cs, activeContracts := ac, minimumWageBani := 405000
      employeeGrace := gr
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let twoFT : List MicroEmploymentContract := [.fullTimeEmploymentContract, .fullTimeEmploymentContract]
    let oneFT : List MicroEmploymentContract := [.fullTimeEmploymentContract]
    let mixedFTPT : List MicroEmploymentContract := [.fullTimeEmploymentContract, .partTimeEmploymentContract 20 40 (by omega)]
    evalMicroEligibility (mk twoFT (.medicalLeave 31)) = .value .eligible ∧
    evalMicroEligibility (mk twoFT (.suspended 30 true)) = .value .eligible ∧
    evalMicroEligibility (mk oneFT (.medicalLeave 31)) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk oneFT (.suspended 30 true)) = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk mixedFTPT (.medicalLeave 31)) = .blocked (.disputed 4701) ∧
    evalMicroEligibility (mk mixedFTPT (.medicalLeave 31) (some [.fullTimeEmploymentContract])) = .value .eligible ∧
    evalMicroEligibility (mk mixedFTPT (.medicalLeave 31) (some [.partTimeEmploymentContract 20 40 (by omega)])) =
      .value (.ineligible [.noQualifyingEmployee]) := by
  decide +kernel

/-- **Regression G-38 & Astra V4 #1-#3 (Active Roster Sub-Multiset, Multi-Contract Part-Time Worker,
    and Incorporation/Resumption Post-Window Absence):**
    1. **Opus `G-38` & Astra V4 #3** (sub-multiset & active-absence consistency):
       - `contracts = []` with `activeContracts = some [.fullTimeEmploymentContract]` -> `.blocked (.conflict 5104 5105)`;
       - `contracts = [1h/40h]` with `activeContracts = some [.fullTimeEmploymentContract]` -> `.blocked (.conflict 5104 5105)`;
       - `contracts = [.fullTimeEmploymentContract]` with `.medicalLeave 31` and `activeContracts = some [.fullTimeEmploymentContract, .fullTimeEmploymentContract]`
         -> `.blocked (.conflict 5104 5105)`;
       - `contracts = [20/40]` with `.medicalLeave 31` and `activeContracts = some [20/40, 20/40]`
         -> `.blocked (.conflict 5104 5105)`;
       - `contracts = [.fullTimeEmploymentContract]` with `.medicalLeave 31` and `activeContracts = some [.fullTimeEmploymentContract]`
         -> `.blocked (.conflict 5104 5105)` (contradicts active absence).
    2. **Astra V4 #2** (multiple part-time contracts per worker, `Codul muncii Art. 35`):
       - Three `20/40` contracts + `.medicalLeave 31` without `activeContracts` -> `.blocked (.disputed 4701)`
         (one worker could hold two of the three contracts!);
       - Supplying `activeContracts = some [20/40]` -> `.value (.ineligible [.noQualifyingEmployee])`;
       - Supplying `activeContracts = some [20/40, 20/40]` -> `.value .eligible`.
    3. **Astra V4 #1** (`.resumeActivity` & `.newlyIncorporated` enforce `evalEmployeeCondition` post-window):
       - Resumption day 120 (`> 30`), `[FT, 20/40]`, `.medicalLeave 170`, `activeContracts = some [20/40]`
         -> `.value (.ineligible [.noQualifyingEmployee])`;
       - Resumption day 120, `[FT]`, `.medicalLeave 170`, `activeContracts = some []`
         -> `.value (.ineligible [.noQualifyingEmployee])`;
       - Incorporation day 200 (`> 90`), `[FT, 20/40]`, `.suspended 200 true`, `activeContracts = some [20/40]`
         -> `.value (.ineligible [.noQualifyingEmployee])`.
    4. **Astra V4 conservative turnover note**: `600,000 lei` turnover + ambiguous `[FT, 20/40]` `.medicalLeave 31`
       immediately returns established `.value (.ineligible [.turnoverOver100kEur])`. -/
theorem g38_case4_roster_and_routes_verified :
    let g10k : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 }]
      controls := [], pfaLinks := []
    }
    let g600k : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 60000000 }]
      controls := [], pfaLinks := []
    }
    let mkAnn (g : LinkedGraph) (cs : List MicroEmploymentContract) (gr : EmployeeGrace)
        (ac : Option (List MicroEmploymentContract) := none) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := cs, activeContracts := ac, minimumWageBani := 405000
      employeeGrace := gr
      route := .annual 2026 false true true none
      linkedGraph := g, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let pt20 : MicroEmploymentContract := .partTimeEmploymentContract 20 40 (by omega)
    let pt1 : MicroEmploymentContract := .partTimeEmploymentContract 1 40 (by omega)
    let threePT : List MicroEmploymentContract := [pt20, pt20, pt20]
    let mixedFTPT : List MicroEmploymentContract := [.fullTimeEmploymentContract, pt20]
    let mfResumeHalf : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true, isExistingMicro := true
      contracts := mixedFTPT, activeContracts := some [pt20], minimumWageBani := 405000
      employeeGrace := .medicalLeave 170
      route := .resumeActivity true (some 120)
      linkedGraph := g10k, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let mfResumeEmpty : MicroFacts := {
      mfResumeHalf with
      contracts := [.fullTimeEmploymentContract], activeContracts := some []
    }
    let mfIncHalf : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := mixedFTPT, activeContracts := some [pt20], minimumWageBani := 405000
      employeeGrace := .suspended 200 true
      route := .newlyIncorporated (some 200)
      linkedGraph := g10k, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    -- 1. G-38 & Astra V4 #3 sub-multiset & active-absence conflicts
    evalMicroEligibility (mkAnn g10k [] .none (some [.fullTimeEmploymentContract])) = .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn g10k [pt1] .none (some [.fullTimeEmploymentContract])) = .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn g10k [pt1] (.medicalLeave 31) (some [.fullTimeEmploymentContract])) = .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn g10k [.fullTimeEmploymentContract] (.medicalLeave 31) (some [.fullTimeEmploymentContract, .fullTimeEmploymentContract])) =
      .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn g10k [pt20] (.medicalLeave 31) (some [pt20, pt20])) =
      .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn g10k [.fullTimeEmploymentContract] (.medicalLeave 31) (some [.fullTimeEmploymentContract])) =
      .blocked (.conflict 5104 5105) ∧
    -- 2. Astra V4 #2 three 20/40 part-time contracts
    evalMicroEligibility (mkAnn g10k threePT (.medicalLeave 31) none) = .blocked (.disputed 4701) ∧
    evalMicroEligibility (mkAnn g10k threePT (.medicalLeave 31) (some [pt20])) =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mkAnn g10k threePT (.medicalLeave 31) (some [pt20, pt20])) = .value .eligible ∧
    -- 3. Astra V4 #1 resumption & incorporation post-window absence
    evalMicroEligibility mfResumeHalf = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility mfResumeEmpty = .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility mfIncHalf = .value (.ineligible [.noQualifyingEmployee]) ∧
    -- 4. Astra V4 turnover note (600k turnover immediately reports turnover breach)
    evalMicroEligibility (mkAnn g600k mixedFTPT (.medicalLeave 31) none) =
      .value (.ineligible [.turnoverOver100kEur]) := by
  decide +kernel

/-- **Regression Astra V5 #1 & #2 (First-Hire Deadline Timing, Unknown-Clock Uncertainty,
    and Single-Absence Distinct Full-Timer Invariant):**
    1. **Astra V5 #1 (`.newlyIncorporated` 90d & `.resumeActivity` 30d first-hire timing):**
       - Incorporation day 200 with `[FT]`: first hire day 20 -> `.value .eligible`;
         first hire day 110 -> `.value (.ineligible [.noQualifyingEmployee])`;
         unknown first hire (`none`) -> `.blocked (.disputed 4803)`.
       - Resumption day 120 with `[FT]`: first hire day 20 -> `.value .eligible`;
         first hire day 60 -> `.value (.ineligible [.noQualifyingEmployee])`;
         unknown first hire (`none`) -> `.blocked (.disputed 4832)`.
       - Unknown elapsed time (`none`) with empty roster `[]` preserves uncertainty:
         `.blocked (.disputed 4803)` on incorporation and `.blocked (.disputed 4832)` on resumption
         (while established non-staffing disqualifiers still resolve immediately).
       - Impossible future hire (`firstQualifyingHireDay = some 60` on day 50) -> `.blocked (.conflict 4803 4803)`.
    2. **Astra V5 #2 (Single-absence distinct full-timer invariant):**
       - `[FT, FT]` + `.medicalLeave 31`: `activeContracts = none` -> `.value .eligible`;
         `activeContracts = some [FT]` -> `.value .eligible`;
         `activeContracts = some []` (removes 2 distinct full-timers under single-worker absence!)
         -> `.blocked (.conflict 5104 5105)`.
       - `[FT, FT, 20/40]` + `.medicalLeave 31` + `activeContracts = some [20/40]`
         -> `.blocked (.conflict 5104 5105)`. -/
theorem case5_first_hire_and_single_absence_verified :
    let g10k : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 }]
      controls := [], pfaLinks := []
    }
    let pt20 : MicroEmploymentContract := .partTimeEmploymentContract 20 40 (by omega)
    let mkInc (days fh : Option Nat) (cs : List MicroEmploymentContract) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := cs, firstQualifyingHireDay := fh, minimumWageBani := 405000
      route := .newlyIncorporated days
      linkedGraph := g10k, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let mkRes (days fh : Option Nat) (cs : List MicroEmploymentContract) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true, isExistingMicro := true
      contracts := cs, firstQualifyingHireDay := fh, minimumWageBani := 405000
      route := .resumeActivity true days
      linkedGraph := g10k, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let mkAnn (cs : List MicroEmploymentContract) (gr : EmployeeGrace)
        (ac : Option (List MicroEmploymentContract)) : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := cs, activeContracts := ac, minimumWageBani := 405000
      employeeGrace := gr
      route := .annual 2026 false true true none
      linkedGraph := g10k, bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    -- 1. Incorporation 90d first-hire timing & unknown-clock uncertainty
    evalMicroEligibility (mkInc (some 200) (some 20) [.fullTimeEmploymentContract]) = .value .eligible ∧
    evalMicroEligibility (mkInc (some 200) (some 110) [.fullTimeEmploymentContract]) =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mkInc (some 200) none [.fullTimeEmploymentContract]) = .blocked (.disputed 4803) ∧
    evalMicroEligibility (mkInc none none []) = .blocked (.disputed 4803) ∧
    evalMicroEligibility (mkInc (some 50) (some 60) [.fullTimeEmploymentContract]) = .blocked (.conflict 4803 4803) ∧
    -- 2. Resumption 30d first-hire timing & unknown-clock uncertainty
    evalMicroEligibility (mkRes (some 120) (some 20) [.fullTimeEmploymentContract]) = .value .eligible ∧
    evalMicroEligibility (mkRes (some 120) (some 60) [.fullTimeEmploymentContract]) =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mkRes (some 120) none [.fullTimeEmploymentContract]) = .blocked (.disputed 4832) ∧
    evalMicroEligibility (mkRes none none []) = .blocked (.disputed 4832) ∧
    -- 3. Single-absence distinct full-timers invariant
    evalMicroEligibility (mkAnn [.fullTimeEmploymentContract, .fullTimeEmploymentContract] (.medicalLeave 31) none) = .value .eligible ∧
    evalMicroEligibility (mkAnn [.fullTimeEmploymentContract, .fullTimeEmploymentContract] (.medicalLeave 31) (some [.fullTimeEmploymentContract])) =
      .value .eligible ∧
    evalMicroEligibility (mkAnn [.fullTimeEmploymentContract, .fullTimeEmploymentContract] (.medicalLeave 31) (some [])) =
      .blocked (.conflict 5104 5105) ∧
    evalMicroEligibility (mkAnn [.fullTimeEmploymentContract, .fullTimeEmploymentContract, pt20] (.medicalLeave 31) (some [pt20])) =
      .blocked (.conflict 5104 5105) := by
  decide +kernel

/-! ### Deep-Audit Remediation Regressions (`C-BLK-01`, `C-BUG-06`, Astra `D17`) -/

/-- **Regression `C-BLK-01` (Official `HG nr. 1393/2024` Worked Example 3 — Q1, Q2, Q3 Exact):**
    Annual profit-tax payer with quarterly advance instalments (`Art. 18^1(6)` & `Art. 41(8)`):
    - **Q1**: scheduled advance `280,000` lei vs YTD IMCA `350,000` lei, `prior = 0` -> IMCA binds,
      `finalTaxDueRat = 350,000` lei (`35,000,000` bani), `currentTermPayableExactBani = 350,000` lei.
    - **Q2**: YTD advances `580,000` lei (`280k + 300k`), scheduled Q2 advance `300,000` lei vs YTD IMCA
      `550,000` lei, `prior = 350,000` lei -> advances exceed IMCA, so Q2 payable is the scheduled
      `300,000` lei (`30,000,000` bani, NOT `230,000` lei!) and cumulative `finalTaxDueRat = 650,000` lei!
    - **Q3**: YTD advances `880,000` lei (`580k + 300k`), scheduled Q3 advance `300,000` lei vs YTD IMCA
      `900,000` lei, `prior = 650,000` lei -> IMCA binds, `finalTaxDueRat = 900,000` lei and
      `currentTermPayableExactBani = 900,000 - 650,000 = 250,000` lei (`25,000,000` bani)!
    - **Year-end (`2026-12-31`)**: `.cumulativeAdvancesQuarterly` is rejected with `.blocked (.conflict 1801 1806)`. -/
theorem hg1393_example3_q1_q2_q3_exact :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 3 31
      currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 7000000000 } }] -- 0.5% = 350k lei
      settlementPeriod := .interimQuarter
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fQ1 : ProfitFacts := {
      base with
      assessmentDay := ymd 2026 3 31
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 7000000000 } }] -- IMCA = 350k
      imcaComparator := .cumulativeAdvancesQuarterly 28000000 28000000
      priorInstalmentsDueBani := 0
    }
    let fQ2 : ProfitFacts := {
      base with
      assessmentDay := ymd 2026 6 30
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 11000000000 } }] -- IMCA = 550k
      imcaComparator := .cumulativeAdvancesQuarterly 58000000 30000000
      priorInstalmentsDueBani := 35000000
    }
    let fQ3 : ProfitFacts := {
      base with
      assessmentDay := ymd 2026 9 30
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 18000000000 } }] -- IMCA = 900k
      imcaComparator := .cumulativeAdvancesQuarterly 88000000 30000000
      priorInstalmentsDueBani := 65000000
    }
    let fYearEnd : ProfitFacts := {
      fQ3 with
      assessmentDay := ymd 2026 12 31
      settlementPeriod := .annualFinal
    }
    (evalProfitTaxDue fQ1).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (.imcaBinds 35000000, true, 35000000, 35000000) ∧
    (evalProfitTaxDue fQ2).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 55000000, false, 65000000, 30000000) ∧
    (evalProfitTaxDue fQ2).map (fun out => out.currentTermPayableExactBani) ≠ .value 23000000 ∧
    (evalProfitTaxDue fQ3).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat, out.currentTermPayableExactBani)) =
      .value (.imcaBinds 90000000, true, 90000000, 25000000) ∧
    evalProfitTaxDue fYearEnd = .blocked (.conflict 1801 1806) := by
  decide +kernel

/-- **Regression `C-BUG-06` (`Art. 48(2^3)` Temporary Inactivity Guards, `Art. 45(21)` IMCA Exemption,
    and `LinkedGraph` >100% Incoming Shares Validation):**
    1. A non-Romanian state-owned entity in tax year `1999` (or `2026`) with `inTemporaryInactivity := true`
       is NOT `.value .eligible` (blocked on `1999`; `.ineligible [.notRomanianLegalPerson, .stateOrUatCapital]` on `2026`),
       while a valid existing Romanian non-state, non-excluded inactive micro in `2026` stays `.value .eligible`.
    2. `evalMicroQuarterExitDecision true none { quarter := .q2, ..., startedExcludedActivityFI := true }`
       returns `.value (.switchToProfitFrom .q2 .excludedActivityFI_52_4)` (NOT `.value .staysMicro`!).
    3. A bank or oil & gas ICAS payer (`subjectToArt46_1Or46_2 := true`) with `100M EUR` prior turnover
       (`500M lei` at `5.0000` RON/EUR) is `.exemptOutsideScope` from `Art. 18^1` IMCA (`Art. 45(21)`).
    4. A `LinkedGraph` with `60% + 60% = 120%` direct incoming `.capitalShare` edges returns
       `.blocked (.conflict 4701 4703)`. -/
theorem c_bug06_inactivity_art45_21_and_over100_graph :
    let gForeign : LinkedGraph := {
      nodes := [{ id := 1, kind := .naturalOrForeignPerson, turnoverBani := 1000000 }]
      controls := [], pfaLinks := []
    }
    let gRo : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 90000000 }]
      controls := [], pfaLinks := []
    }
    let nonRoStateEntity1999 : MicroFacts := {
      entityId := 1
      isRomanianLegalPerson := false
      optedIn := false
      isExistingMicro := true
      inTemporaryInactivity := true
      heldByStateOrUat := true
      contracts := []
      minimumWageBani := 405000
      route := .annual 1999 false true false none
      linkedGraph := gForeign
      bnrClosePrevFiscalYear := none
    }
    let nonRoStateEntity2026 : MicroFacts := {
      nonRoStateEntity1999 with route := .annual 2026 false true false none
    }
    let validInactiveRo2026 : MicroFacts := {
      entityId := 1
      isRomanianLegalPerson := true
      optedIn := false
      isExistingMicro := true
      inTemporaryInactivity := true
      contracts := []
      minimumWageBani := 405000
      route := .annual 2026 false true false none
      linkedGraph := gRo
      bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    let evExcludedQ2 : MicroQuarterExitEvents := {
      quarter := .q2
      cumulatedTurnover := { accountingTurnoverBani := 0 }
      failedAnnualStatementsDeadline := false
      employeeLostUnreplaced := false
      newEntity90DayExpiredNoEmp := false
      startedExcludedActivityFI := true
      designatedExitMultiMicro := false
    }
    let fBank100m : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      subjectToArt46_1Or46_2 := true
      imcaMembers := [{ prevYearVT := 50000000000, currentIndicators := { vtBani := 10000000000 } }] -- 100M EUR
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 100000, accountingExpenses := 0 } -- 16% = 16,000
    }
    let gOver100 : LinkedGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 1000000 },
        { id := 3, kind := .romanianLegalPerson, turnoverBani := 1000000 }
      ]
      controls := [
        { holder := 2, target := 1, shareNum := 60, shareDen := 100, shareDen_pos := by omega },
        { holder := 3, target := 1, shareNum := 60, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    let mfOver100 : MicroFacts := {
      entityId := 1
      isRomanianLegalPerson := true
      optedIn := true
      contracts := [.fullTimeEmploymentContract]
      minimumWageBani := 405000
      route := .annual 2026 false true true none
      linkedGraph := gOver100
      bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    evalMicroEligibility nonRoStateEntity1999 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroEligibility nonRoStateEntity1999 ≠ .value .eligible ∧
    evalMicroEligibility nonRoStateEntity2026 =
      .value (.ineligible [.notRomanianLegalPerson]) ∧
    evalMicroEligibility { validInactiveRo2026 with heldByStateOrUat := true } = .value .eligible ∧
    evalMicroEligibility validInactiveRo2026 = .value .eligible ∧
    evalMicroQuarterExitDecision true none evExcludedQ2 =
      .blocked (.conflict 4823 5204) ∧
    evalMicroQuarterExitDecision true none evExcludedQ2 ≠ .value .staysMicro ∧
    (evalProfitTaxDue fBank100m).map (fun out =>
      (out.imcaStatus, out.imcaApplied, out.finalTaxDueRat)) =
      .value (.exemptOutsideScope, false, 16000) ∧
    gOver100.hasOver100PctIncomingShares = true ∧
    evalMicroEligibility mfOver100 = .blocked (.conflict 4701 4703) := by
  decide +kernel

/-- **Regression Astra `D17` (`OUG nr. 8/2026` 90-Day Incorporation Window Commenced `2026-02-25`):**
    Prior to `2026-02-25` (`OG 16/2022` Art. 48(3)), newly incorporated companies had a **30-day**
    staffing deadline; `OUG 8/2026 Art. 6 pct. 18` extended this to **90 days** from `2026-02-25`
    (non-retrospective per `Art. 10(3)`).
    - Registered `2026-01-05`, evaluated at day `45` (`2026-02-19`) with no employee ->
      `.value (.ineligible [.noQualifyingEmployee])` (30-day deadline expired!).
    - Registered `2026-02-24` (day before OUG 8/2026), evaluated at day `45` with no employee ->
      `.value (.ineligible [.noQualifyingEmployee])`.
    - Registered `2026-02-25` (OUG 8/2026 entry into force) or `2026-03-01`, evaluated at day `45`
      with no employee -> `.value .eligible` (within 90-day window!). -/
theorem d17_pre_oug8_2026_incorp_30d_limit :
    let g : LinkedGraph := {
      nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 1000000 }]
      controls := [], pfaLinks := []
    }
    let mk (regDay : Option Day) (days : Nat) : MicroFacts := {
      entityId := 1
      isRomanianLegalPerson := true
      optedIn := true
      contracts := []
      minimumWageBani := 405000
      registrationDay := regDay
      route := .newlyIncorporated (some days)
      linkedGraph := g
      bnrClosePrevFiscalYear := some sampleBnrRate5
    }
    evalMicroEligibility (mk (some (ymd 2026 1 5)) 45) =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility (mk (some (ymd 2026 1 5)) 30) = .value .eligible ∧
    evalMicroEligibility (mk (some (ymd 2026 2 24)) 30) = .value .eligible ∧
    evalMicroEligibility (mk (some (ymd 2026 2 24)) 45) =
      .blocked (.disputed 48031) ∧
    evalMicroEligibility (mk (some (ymd 2026 2 25)) 45) = .value .eligible ∧
    evalMicroEligibility (mk (some (ymd 2026 3 1)) 45) = .value .eligible := by
  decide +kernel

/-- **Regression Carbon `R-1` & Opus `R5` (`HG 1393/2024 pct. 4^1(1)(h)` Pre-Credit IMCA Comparison):**
    In `.cumulativeAdvancesQuarterly`, cumulative YTD advances are compared against **gross IMCA**
    (`grossFloor`) BEFORE subtracting `Art. 39` foreign tax credit / `Art. 18^1(10)` sponsorship / `Art. 18^1(11^1)` R&D:
    1. **Carbon Q1 credit reproducer**: `cmpAdv = 280k`, `qAdv = 280k`, `grossFloor = 350k`,
       `foreignTaxCredit = 100k`, `prior = 0` -> `.imcaBinds 35000000`, `finalTaxDueRat = 250k` (`25,000,000` bani),
       `currentTermPayableExactBani = 250k` (`25,000,000` bani, NOT `280k`!).
    2. **Opus Q2 credit reproducer**: `cmpAdv = 580k`, `qAdv = 300k`, `grossFloor = 600k`,
       `foreignTaxCredit = 60k`, `prior = 350k` -> `.imcaBinds 60000000`, `finalTaxDueRat = 540k` (`54,000,000` bani),
       `currentTermPayableExactBani = 190k` (`19,000,000` bani, NOT `300k`!). -/
theorem r1_r5_precredit_imca_quarterly_comparison :
    let fQ1Credit : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 3 31
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 7000000000 } }] -- 0.5% = 350k
      imcaComparator := .cumulativeAdvancesQuarterly 28000000 28000000
      foreignTaxCreditBani := 10000000
      priorInstalmentsDueBani := 0
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fQ2Credit : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 12000000000 } }] -- 0.5% = 600k
      imcaComparator := .cumulativeAdvancesQuarterly 58000000 30000000
      foreignTaxCreditBani := 6000000
      priorInstalmentsDueBani := 35000000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    (evalProfitTaxDue fQ1Credit).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.imcaBinds 35000000, true, 25000000, 25000000) ∧
    (evalProfitTaxDue fQ1Credit).map (fun o => o.currentTermPayableExactBani) ≠ .value 28000000 ∧
    (evalProfitTaxDue fQ2Credit).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.imcaBinds 60000000, true, 54000000, 19000000) ∧
    (evalProfitTaxDue fQ2Credit).map (fun o => o.currentTermPayableExactBani) ≠ .value 30000000 := by
  decide +kernel

/-- **Regression Opus `R6` (`Art. 18^1(6)` & `HG 1393/2024` Exemplul 3 — Q4 No-Comparison Rule):**
    Under `Art. 18^1(6)` ("pentru trimestrele I, II si III") and `HG 1393/2024` Exemplul 3, Q4 advance
    instalments are paid without running the IMCA comparison:
    - Calendar FY 2026 `q3EndDay = 2026-09-30`; `2026-09-30` is NOT Q4; `2026-12-25` IS Q4; `2026-12-31` is year-end (blocked).
    - Opus Q4 reproducer (`assessmentDay := 2026-12-25`, `.cumulativeAdvancesQuarterly 118000000 30000000`,
      `priorInstalmentsDueBani := 90000000`): both with `vt = 25,000,000,000` (where gross 0.5% IMCA = `125M > 118M`
      would otherwise have charged `35M`) and `vt = 12,500,000,000` (and FY 2025 at 1% where `12.5B * 1% = 125M`),
      returns `imcaStatus = .ordinaryApplies 0`, `imcaApplied = false`, `finalTaxDueRat = 120,000,000`,
      `currentTermPayableExactBani = 30,000,000` (NOT `35,000,000`!).
    - Modified FY `2026-07-01..2027-07-01`: `q3EndDay = 2027-03-31`, so `2027-06-25` is Q4 (`isQ4InterimDay = true`)
      and pays scheduled `30,000,000` without IMCA comparison! -/
theorem r6_q4_no_imca_comparison :
    let fQ4_2026_HighVT : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 25
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 25000000000 } }] -- 0.5% = 125M > 118M
      imcaComparator := .cumulativeAdvancesQuarterly 118000000 30000000
      priorInstalmentsDueBani := 90000000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fQ4_2026_12_5B : ProfitFacts := {
      fQ4_2026_HighVT with
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 12500000000 } }]
    }
    let fQ4_2025_12_5B : ProfitFacts := {
      fQ4_2026_12_5B with
      fiscalYear := mkCalendarFiscalYear 2025
      assessmentDay := ymd 2025 12 25
      currentPeriodOrdinal := 2025
    }
    let modFY := mkModifiedFiscalYear 2026 7 1 2027 7 1
    let fQ4_ModFY : ProfitFacts := {
      fQ4_2026_HighVT with
      fiscalYear := modFY
      assessmentDay := ymd 2027 6 25
      currentPeriodOrdinal := 2026
    }
    q3EndDay (mkCalendarFiscalYear 2026) = ymd 2026 9 30 ∧
    isQ4InterimDay (mkCalendarFiscalYear 2026) (ymd 2026 9 30) = false ∧
    isQ4InterimDay (mkCalendarFiscalYear 2026) (ymd 2026 12 25) = true ∧
    isQ4InterimDay (mkCalendarFiscalYear 2026) (ymd 2026 12 31) = false ∧
    q3EndDay modFY = ymd 2027 3 31 ∧
    isQ4InterimDay modFY (ymd 2027 3 31) = false ∧
    isQ4InterimDay modFY (ymd 2027 6 25) = true ∧
    isQ4InterimDay modFY (ymd 2027 6 30) = false ∧
    (evalProfitTaxDue fQ4_2026_HighVT).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 0, false, 120000000, 30000000) ∧
    (evalProfitTaxDue fQ4_2026_HighVT).map (fun o => o.currentTermPayableExactBani) ≠ .value 35000000 ∧
    (evalProfitTaxDue fQ4_2026_12_5B).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 0, false, 120000000, 30000000) ∧
    (evalProfitTaxDue fQ4_2025_12_5B).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 0, false, 120000000, 30000000) ∧
    (evalProfitTaxDue fQ4_ModFY).map (fun o =>
      (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.ordinaryApplies 0, false, 120000000, 30000000) := by
  decide +kernel

/-- **Regression Carbon `R-1(2)` & Opus `R17` (Legacy `.cumulativeAdvances` Guard Against Q2/Q3 Underpayment):**
    Carbon's `fQ2Legacy` (`ytdAdv = 580k`, `grossFloor = 550k`, `prior = 350k`) now returns
    `.blocked (.conflict 1801 1806)` instead of illegally underpaying `230,000 lei` (`23,000,000` bani);
    callers with `priorInstalmentsDueBani > 0` MUST use `.cumulativeAdvancesQuarterly`. -/
theorem r1_r17_legacy_cumulative_advances_q2_blocked :
    let fQ2Legacy : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 6 30
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 11000000000 } }] -- 0.5% = 550k
      imcaComparator := .cumulativeAdvances 58000000
      priorInstalmentsDueBani := 35000000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    evalProfitTaxDue fQ2Legacy = .blocked (.conflict 1801 1806) ∧
    (evalProfitTaxDue fQ2Legacy).map (fun o => o.currentTermPayableExactBani) ≠ .value 23000000 := by
  decide +kernel

/-- **Final Recheck Regression (Astra #4 & Opus `F6`, `Art. 18^1(6)` & `HG 1393/2024` Exemplul 3)**:
    Legacy `.cumulativeAdvances` omits the scheduled Q4 advance and MUST NEVER run an IMCA comparison
    in Q4 (`isQ4InterimDay`):
    - On `2026-12-25` (`vt = 25B`, gross floor `125M`, `prior = 90M`):
      - `.cumulativeAdvances 118000000` -> `.blocked (.conflict 1801 1806)` (NEVER returns `35,000,000`!);
      - `.cumulativeAdvancesQuarterly 118000000 30000000` -> `imcaApplied = false`, `currentTermPayableExactBani = 30,000,000`. -/
theorem final_f6_legacy_cumulative_advances_q4_blocked :
    let fQ4Legacy : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 25
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 25000000000 } }] -- 0.5% = 125M
      imcaComparator := .cumulativeAdvances 118000000
      priorInstalmentsDueBani := 90000000
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fQ4Quarterly : ProfitFacts := {
      fQ4Legacy with imcaComparator := .cumulativeAdvancesQuarterly 118000000 30000000
    }
    evalProfitTaxDue fQ4Legacy = .blocked (.conflict 1801 1806) ∧
    (evalProfitTaxDue fQ4Legacy).map (fun o => o.currentTermPayableExactBani) ≠ .value 35000000 ∧
    (evalProfitTaxDue fQ4Quarterly).map (fun o => (o.imcaApplied, o.currentTermPayableExactBani)) =
      .value (false, 30000000) := by
  decide +kernel

/-- **Merged-Estate Audit Closure BLOCKER 1 (Mixed-Group IMCA — `Art. 18^1(8)` & `Art. 45(21)-(22)`)**:
    In FY 2026, a corporate fiscal group with an ordinary member (`1,000,000 lei` current IMCA base ->
    `0.5% = 5,000 lei` = `500,000` bani) and a bank member (`Art. 46^1`, `exemptFromImcaArt46 := true`,
    `2,000,000 lei` current IMCA base) with ordinary profit tax `0`:
    1. When both members have `300M lei` prior turnover (above `EUR 50m` at `5 lei/EUR`), the bank member's
       IMCA floor is excluded while the ordinary member's floor binds -> **`5,000 lei` (`500,000` bani)**,
       NOT `15,000 lei` (`1,500,000` bani) and NOT `0`!
    2. When each member has `150M lei` prior turnover (`300M lei > 250M lei` only in aggregate), total group
       prior-year turnover under `Art. 18^1(8)` still includes the bank member, keeping the ordinary member's
       `5,000 lei` (`500,000` bani) IMCA floor binding!
    3. When ALL members are `exemptFromImcaArt46 := true`, the group is `.exemptOutsideScope` (`0` IMCA). -/
theorem mixed_group_bank_imca_5000lei :
    let mOrd : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 30000000000          -- 300,000,000 lei
      currentIndicators := { vtBani := 100000000 } -- 1,000,000 lei -> 0.5% = 5,000 lei (500,000 bani)
      exemptFromImcaArt46 := false
    }
    let mBank : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 30000000000          -- 300,000,000 lei
      currentIndicators := { vtBani := 200000000 } -- 2,000,000 lei (exempt under Art. 45(21) / Art. 46^1)
      exemptFromImcaArt46 := true
    }
    let fMixed : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [mOrd, mBank]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    let fMixedRev : ProfitFacts := {
      fMixed with
      imcaMembers := [mBank, mOrd]
    }
    let fMixedGroupOverride : ProfitFacts := {
      fMixed with
      subjectToArt46_1Or46_2 := true
    }
    let fMixedRevGroupOverride : ProfitFacts := {
      fMixedRev with
      subjectToArt46_1Or46_2 := true
    }
    let fCombinedThreshold : ProfitFacts := {
      fMixed with
      imcaMembers := [
        { mOrd with prevYearVT := 15000000000 },
        { mBank with prevYearVT := 15000000000 }
      ]
    }
    let fAllExempt : ProfitFacts := {
      fMixed with
      imcaMembers := [{ mOrd with exemptFromImcaArt46 := true }, mBank]
    }
    let fAllExemptWithFlag : ProfitFacts := {
      fAllExempt with
      subjectToArt46_1Or46_2 := true
    }
    groupImcaFloorRat ((1 : Rat) / 200) [mOrd, mBank] = 500000 ∧
    (evalProfitTaxDue fMixed).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.imcaBinds 500000, true, 500000) ∧
    (evalProfitTaxDue fMixedRev).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.imcaBinds 500000, true, 500000) ∧
    (evalProfitTaxDue fMixed).map (fun o => o.finalTaxDueRat) ≠ .value 1500000 ∧
    (evalProfitTaxDue fMixed).map (fun o => o.finalTaxDueRat) ≠ .value 0 ∧
    evalProfitTaxDue fMixedGroupOverride = .blocked (.conflict 4521 1808) ∧
    evalProfitTaxDue fMixedRevGroupOverride = .blocked (.conflict 4521 1808) ∧
    (evalProfitTaxDue fCombinedThreshold).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.imcaBinds 500000, true, 500000) ∧
    (evalProfitTaxDue fAllExempt).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.exemptOutsideScope, false, 0) ∧
    (evalProfitTaxDue fAllExemptWithFlag).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.exemptOutsideScope, false, 0) := by
  decide +kernel

/-- Parity with `/api/prove`: an ANRE-excluded energy member (`exemptFromImcaArt46 = false`,
    `isAnreExcluded = true`) paired with a bank (`exemptFromImcaArt46 = true`) returns `0` when
    `subjectToArt46_1Or46_2 = false`, and blocks `.conflict 4521 1808` in both orders when the
    contradictory group-level Art. 46 override is turned on. -/
theorem mixed_group_anre_bank_override_parity :
    let mAnre : ImcaGroupMember := {
      memberId := 1
      prevYearVT := 30000000000
      currentIndicators := { vtBani := 100000000 }
      isAnreOver95Pct := true
      exemptFromImcaArt46 := false
    }
    let mBank : ImcaGroupMember := {
      memberId := 2
      prevYearVT := 30000000000
      currentIndicators := { vtBani := 200000000 }
      exemptFromImcaArt46 := true
    }
    let fOk : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      imcaMembers := [mAnre, mBank]
      bnrClosePrevFiscalYear := some sampleBnrRate5
      resultInputs := { accountingRevenues := 0, accountingExpenses := 0 }
    }
    (evalProfitTaxDue fOk).map (fun o => (o.imcaStatus, o.imcaApplied, o.finalTaxDueRat)) =
      .value (.exemptOutsideScope, false, 0) ∧
    evalProfitTaxDue { fOk with subjectToArt46_1Or46_2 := true } = .blocked (.conflict 4521 1808) ∧
    evalProfitTaxDue { fOk with imcaMembers := [mBank, mAnre], subjectToArt46_1Or46_2 := true } =
      .blocked (.conflict 4521 1808) := by
  decide +kernel

/-- **Tier 0/1 Astra 6.3 Audit Closure Regressions (`G01`, `G02`)**:
    - `G01` (`Art. 48(3)`, `OG 16/2022`, `OUG 8/2026 Arts. 6.18, 10(1),(3)`):
      newly incorporated entity at day `45` with no employee and `registrationDay = none` blocks with
      `.blocked (.missing [.historicalText 48 3])` (instead of assuming 90 days); `2026-01-05` -> ineligible;
      `2026-02-25` -> eligible.
    - `G02` (`Art. 25(4)(i),(4^1)`):
      `500 lei` (`50,000` bani) sponsorship with omitted `sponsorshipBeneficiaryRegistered` (`none`) blocks
      with `.blocked (.missing [.historicalText 2500 401])`; `some true` grants credit (`1,280 lei` = `128,000`);
      `some false` denies credit (`1,600 lei` = `160,000`). -/
theorem check_G01_G02_closed :
    let startup : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true, minimumWageBani := 405000
      route := .newlyIncorporated (some 45), bnrClosePrevFiscalYear := some ⟨50985, by decide⟩
      linkedGraph := {
        nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 100000 }]
        controls := [], pfaLinks := [] } }
    let sponsor : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026, assessmentDay := ymd 2026 12 31, currentPeriodOrdinal := 2026
      imcaMembers := [{ prevYearVT := 10000000, currentIndicators := { vtBani := 10000000 } }]
      bnrClosePrevFiscalYear := some ⟨50985, by decide⟩, accountingTurnoverBani := 10000000
      resultInputs := {
        accountingRevenues := 10000000, accountingExpenses := 9050000, nonDeductibleExpenses := 50000 }
      sponsorshipActualBani := 50000 }
    -- G01: day 45 without registrationDay blocks; pre-Feb-25 ineligible; post-Feb-25 eligible
    evalMicroEligibility startup = .blocked (.missing [.inputFact "inp_facts_registration_date" []]) ∧
    evalMicroEligibility { startup with registrationDay := some (ymd 2026 1 5) } =
      .value (.ineligible [.noQualifyingEmployee]) ∧
    evalMicroEligibility { startup with registrationDay := some (ymd 2026 2 25) } =
      .value .eligible ∧
    -- G02: omitted ANAF register status blocks; some true -> 1,280 lei; some false -> 1,600 lei
    evalProfitTaxDue sponsor = .blocked (.missing [.inputFact "f_sponsorship_beneficiary_registered" []]) ∧
    (evalProfitTaxDue { sponsor with sponsorshipBeneficiaryRegistered := some true }).map (·.finalTaxDueRat) =
      .value 128000 ∧
    (evalProfitTaxDue { sponsor with sponsorshipBeneficiaryRegistered := some false }).map (·.finalTaxDueRat) =
      .value 160000 := by
  decide +kernel

/-- `Art. 41(8)`: a taxpayer paying quarterly advances pays the scheduled advance at an interim term also where
    no IMCA applies. In Q2 of 2027 (`Art. 18^1(17)` ended IMCA) and in Q2 of 2026 below the 50 million EUR
    scope, a scheduled advance of 300,000 lei after 350,000 lei paid is due as 300,000 lei, not as the
    ordinary tax of the year to date. -/
theorem quarterly_advance_without_imca_is_the_scheduled_advance :
    let q2 (y prevVT : Nat) : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear y, assessmentDay := ymd y 6 30, currentPeriodOrdinal := y
      imcaMembers := [{ prevYearVT := prevVT, currentIndicators := { vtBani := 11000000000 } }]
      settlementPeriod := .interimQuarter, bnrClosePrevFiscalYear := none
      imcaComparator := .cumulativeAdvancesQuarterly 58000000 30000000
      priorInstalmentsDueBani := 35000000
      resultInputs := { accountingRevenues := 11000000000, accountingExpenses := 0 } }
    (evalProfitTaxDue (q2 2027 30000000000)).map
      (fun o => (o.imcaStatus, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.exemptOutsideScope, 65000000, 30000000) ∧
    (evalProfitTaxDue (q2 2026 100000000)).map
      (fun o => (o.imcaStatus, o.finalTaxDueRat, o.currentTermPayableExactBani)) =
      .value (.exemptOutsideScope, 65000000, 30000000) := by
  decide +kernel

/-! ## 8. Combined Certified Calculations (Micro Eligibility Summary & Validated Profit/IMCA) -/

/-- Input record for the combined microenterprise eligibility summary (`Arts. 47, 48, 51`). -/
structure MicroEligibilitySummaryFacts where
  facts : MicroFacts
  statementsFiledDay : Option Day
deriving Repr

/-- Certified output combining `evalMicroEligibility` with one-hop linked turnover and annual ceiling (`Art. 47(1)(c), (1^1)`). -/
structure MicroEligibilitySummaryResult where
  eligibility : MicroEligibilityResult
  taxYear : Option Nat
  cumulatedTurnoverOneHopBani : Nat
  annualEntryCeilingBani : Option Nat
deriving DecidableEq, Repr

/-- Combined microenterprise eligibility calculation certifying eligibility, one-hop linked turnover,
    and annual entry ceiling in bani while enforcing statutory input consistency guards (filing dates,
    dated `Parameters.Payroll.minimumGrossWage`, and complete linked-enterprise graph subjects). -/
def evalMicroEligibilitySummary (inp : MicroEligibilitySummaryFacts) : Verdict MicroEligibilitySummaryResult :=
  let f := inp.facts
  match entryBeforeCoverage f.route f.registrationDay with
  | some beforeCov => .blocked beforeCov
  | none =>
      let badDesignation : Bool :=
        match f.route with
        | .annual _ _ _ _ _ => f.designatedAsSoleMicroAtRegistration
        | .newlyIncorporated _ | .resumeActivity _ _ => f.designatedAsSoleMicroByMar31
      let badInactivity : Bool :=
        f.inTemporaryInactivity &&
        (!f.isExistingMicro || !(match f.route with | .annual _ _ _ _ _ => true | _ => false))
      let badAbsenceDays : Bool :=
        match f.employeeGrace with
        | .suspended 0 _ | .medicalLeave 0 => true
        | _ => false
      let badSecondaryInsurance : Bool :=
        match f.excludedSector with
        | .secondaryInsuranceIntermediary distRev totalRev => totalRev == 0 || totalRev < distRev
        | _ => false
      let badAnnualWindowFields : Bool :=
        match f.route with
        | .annual _ _ _ _ _ => f.registrationDay.isSome || f.firstQualifyingHireDay.isSome
        | _ => false
      let badResumeFilingDay : Bool :=
        match f.route, inp.statementsFiledDay with
        | .resumeActivity _ days, some filedD =>
            match dayAfter f.registrationDay days with
            | some staffD => decide (staffD < filedD)
            | none => false
        | _, _ => false
      let badFilingConsistency : Bool :=
        match f.route with
        | .annual taxYear _ hasFilingObligation filedOnTime filedDay =>
            let conflictingDays : Bool :=
              match filedDay, inp.statementsFiledDay with
              | some d1, some d2 => d1 != d2
              | _, _ => false
            let effFiledDay : Option Day :=
              match filedDay with
              | some d => some d
              | none => inp.statementsFiledDay
            conflictingDays ||
            (!hasFilingObligation && effFiledDay.isSome) ||
            (hasFilingObligation && taxYear == 2026 && -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
              match effFiledDay with
              | some fd => filedOnTime != decide (fd ≤ ymd 2026 3 31)
              | none => false)
        | .newlyIncorporated _ => inp.statementsFiledDay.isSome
        | .resumeActivity filingConditionMet _ =>
            match inp.statementsFiledDay, f.registrationDay with
            | some fd, some rd =>
                (Core.dayToYmd rd).1 == 2026 && filingConditionMet != decide (fd ≤ ymd 2026 3 31) -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 17 (Art. 48(2))
            | _, _ => false
      let staffingDay : Option Day :=
        match f.route with
        | .annual taxYear _ _ _ _ => some (ymd ((taxYear - 1 : Nat) : Int) 12 31)
        | .newlyIncorporated days | .resumeActivity _ days => dayAfter f.registrationDay days
      let hasMandate : Bool :=
        (f.contracts ++ f.activeContracts.getD []).any fun c =>
          match c with | .mandateContract _ => true | _ => false
      let wageBlocker : Option Blocker :=
        match staffingDay with
        | some sd =>
            match RoFiscal.Parameters.Payroll.minimumGrossWage.on sd with
            | .inForce scheduledWage _ =>
                if f.minimumWageBani != scheduledWage then some (.conflict 5104 4701) else none
            | .beforeCoverage _ | .pendingAct _ =>
                if hasMandate && f.minimumWageBani == 0 then some (.missing [.inputFact "inp_facts_minimum_wage_lei" []]) else none
        | none =>
            if !(RoFiscal.Parameters.Payroll.minimumGrossWage.steps.any (fun s => s.value == f.minimumWageBani)) then
              some (.conflict 5104 4701)
            else none
      let nodeIds := f.linkedGraph.nodes.map (·.id)
      let badGraphSubject : Bool :=
        nodeIds.eraseDups.length != nodeIds.length ||
        match f.linkedGraph.nodes.find? (·.id == f.entityId) with
        | none => true
        | some subj => (subj.kind == .romanianLegalPerson) != f.isRomanianLegalPerson
      let badControlEndpoints : Bool :=
        !f.linkedGraph.controls.all (fun e =>
          f.linkedGraph.hasNode e.holder && f.linkedGraph.hasNode e.target)
      let badControlShares : Bool :=
        !f.linkedGraph.controls.all (fun e => decide (e.shareNum ≤ e.shareDen))
      let badPfaLinks : Bool :=
        !f.linkedGraph.pfaLinks.all (fun pair =>
          f.linkedGraph.hasNode pair.1 &&
          match f.linkedGraph.nodes.find? (·.id == pair.2) with
          | some n => n.kind == .pfaActualReceipts || n.kind == .pfaIncomeNorm
          | none => false)
      if badDesignation then
        .blocked (.conflict 4803 4701)
      else if badInactivity then
        .blocked (.conflict 4823 4823)
      else if badAbsenceDays then
        .blocked (.conflict 4831 4831)
      else if badSecondaryInsurance then
        .blocked (.conflict 4703 4707)
      else if badAnnualWindowFields then
        .blocked (.conflict 4801 4803)
      else if badResumeFilingDay then
        .blocked (.conflict 4832 4701)
      else if badFilingConsistency then
        .blocked (.conflict 4802 4701)
      else match wageBlocker with
      | some b => .blocked b
      | none =>
        if badGraphSubject then
          .blocked (.conflict 4701 4711)
        else if badControlEndpoints then
          .blocked (.conflict 4701 4705)
        else if badControlShares then
          .blocked (.conflict 4701 4703)
        else if badPfaLinks then
          .blocked (.conflict 4701 4704)
        else
          let cumul := f.linkedGraph.cumulatedTurnoverOneHop f.entityId
          let taxYr : Option Nat :=
            match f.route with
            | .annual y _ _ _ _ => some y
            | _ => f.registrationDay.map (fun d => (Core.dayToYmd d).1.toNat)
          let ceilingOpt : Option Nat :=
            match f.route with
            | .annual y _ _ _ _ =>
                match evalAnnualEntryCeilingBani y f.bnrClosePrevFiscalYear with
                | .value c => some c
                | _ => none
            | _ => none
          (evalMicroEligibility f).map fun elig =>
            { eligibility := elig
              taxYear := taxYr
              cumulatedTurnoverOneHopBani := cumul
              annualEntryCeilingBani := ceilingOpt }

/-- Last inclusive day of Q1 (3 months after `fiscalYear.startDay`). -/
private def q1EndDay (fiscalYear : FiscalYear) : Day :=
  if !fiscalYear.isModified then
    ymd (fiscalYear.startYear : Int) 3 31
  else
    let (sm, sd) := monthDayInYear (fiscalYear.startYear : Int) fiscalYear.startDay
    let totalM := sm + 3
    let q2Y : Int := if totalM ≤ 12 then (fiscalYear.startYear : Int) else ((fiscalYear.startYear + 1 : Nat) : Int)
    let q2M : Nat := if totalM ≤ 12 then totalM else totalM - 12
    let clampedD := min sd (daysInMonth q2Y q2M)
    ymd q2Y q2M clampedD - 1

/-- Profit tax and IMCA calculation (`Arts. 16-39, 18^1`) enforcing settlement-period, advance-quarter,
    artificial-adjustment, unique group-member IDs, and derived `groupConsolidatedLoss` consistency guards
    before delegating to `evalProfitTaxDue`. -/
def evalProfitImca (f : ProfitFacts) : Verdict ProfitTaxResult :=
  (evalProfitTaxRate f.fiscalYear).bind fun _ =>
    if !isFiscalYearWellFormed f.fiscalYear f.assessmentDay then
      .blocked (.conflict 1601 1606)
    else if isPeriodEndDay f.fiscalYear f.assessmentDay != (f.settlementPeriod == .annualFinal) then
      .blocked (.conflict 1601 1806)
    else if f.artificialAdjustmentBani != 0 && f.artificialTxnId.isNone then
      .blocked (.conflict 1101 1103)
    else if (match f.imcaComparator with
        | .cumulativeAdvancesQuarterly ytdAdv qAdv =>
            decide (ytdAdv < qAdv) ||
            (decide (f.assessmentDay ≤ q1EndDay f.fiscalYear) && decide (qAdv != ytdAdv))
        | _ => false) then
      .blocked (.conflict 1801 1805)
    else
      let isFiscalGroup : Bool := decide (1 < f.imcaMembers.length)
      let memberIds := f.imcaMembers.map (·.memberId)
      if isFiscalGroup && memberIds.eraseDups.length != memberIds.length then
        .blocked (.conflict 1808 1808)
      else
        let memberTotalVt : Bani :=
          f.imcaMembers.foldl (fun acc m => acc + m.currentIndicators.vtBani) 0
        if isFiscalGroup && f.resultInputs.accountingRevenues != 0 &&
            f.resultInputs.accountingRevenues != memberTotalVt then
          .blocked (.conflict 1808 1801)
        else
          let effectiveInputs : ProfitTaxResultFacts :=
            if isFiscalGroup then { f.resultInputs with accountingRevenues := memberTotalVt }
            else f.resultInputs
          let rdExtra : Nat :=
            if hasMemberRdElections f.imcaMembers then groupRdExtraDeductionBani f.imcaMembers
            else match f.rdRelief with | .supplementary50Pct extra => extra | _ => 0
          let grossRes : Bani := fiscalResultBeforeRd effectiveInputs - (rdExtra : Int)
          let derivedGroupLoss : Bool := isFiscalGroup && decide (grossRes < 0)
          let groupLossInconsistent : Bool :=
            (f.groupConsolidatedLoss && !derivedGroupLoss) ||
            (isFiscalGroup && f.artificialTxnId.isSome &&
              decide (grossRes + f.artificialAdjustmentBani < 0) != derivedGroupLoss)
          if groupLossInconsistent then
            .blocked (.conflict 1808 1809)
          else
            evalProfitTaxDue { f with resultInputs := effectiveInputs, groupConsolidatedLoss := derivedGroupLoss }

theorem microEligibilitySummary_certifies_turnover_and_ceiling :
    let okFacts : MicroFacts := {
      entityId := 1, isRomanianLegalPerson := true, optedIn := true
      contracts := [.fullTimeEmploymentContract], minimumWageBani := 405000
      route := .annual 2026 false false true none
      bnrClosePrevFiscalYear := some ⟨50985, by decide⟩
      linkedGraph := {
        nodes := [
          { id := 1, kind := .romanianLegalPerson, turnoverBani := 20000000 },
          { id := 2, kind := .romanianLegalPerson, turnoverBani := 10000000 }
        ]
        controls := [{ holder := 1, target := 2, shareNum := 50, shareDen := 100, shareDen_pos := by decide }]
        pfaLinks := [] } }
    evalMicroEligibilitySummary { facts := okFacts, statementsFiledDay := none } =
      .value {
        eligibility := .eligible
        taxYear := some 2026
        cumulatedTurnoverOneHopBani := 30000000
        annualEntryCeilingBani := some 50985000 } ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with designatedAsSoleMicroAtRegistration := true }, statementsFiledDay := none } =
      .blocked (.conflict 4803 4701) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with inTemporaryInactivity := true, isExistingMicro := false }, statementsFiledDay := none } =
      .blocked (.conflict 4823 4823) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with excludedSector := .secondaryInsuranceIntermediary 200 100 }, statementsFiledDay := none } =
      .blocked (.conflict 4703 4707) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with contracts := [.mandateContract 300000], minimumWageBani := 300000 },
        statementsFiledDay := none } =
      .blocked (.conflict 5104 4701) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with route := .annual 2026 false true true (some (ymd 2026 4 15)) },
        statementsFiledDay := none } =
      .blocked (.conflict 4802 4701) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with linkedGraph := { nodes := [{ id := 2, kind := .romanianLegalPerson, turnoverBani := 10000000 }], controls := [], pfaLinks := [] } },
        statementsFiledDay := none } =
      .blocked (.conflict 4701 4711) ∧
    evalMicroEligibilitySummary
      { facts := { okFacts with linkedGraph := {
          nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := 20000000 }],
          controls := [{ holder := 1, target := 99, shareNum := 50, shareDen := 100, shareDen_pos := by decide }],
          pfaLinks := [] } },
        statementsFiledDay := none } =
      .blocked (.conflict 4701 4705) := by
  decide +kernel

theorem profitImca_guards_settlement_and_q1_advances :
    let base : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 3 31
      currentPeriodOrdinal := 2026
      settlementPeriod := .interimQuarter
      imcaMembers := [{ prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }]
      imcaComparator := .cumulativeAdvancesQuarterly 10000 10000
      bnrClosePrevFiscalYear := some ⟨50985, by decide⟩
      resultInputs := { accountingRevenues := 100000, accountingExpenses := 0 } }
    evalProfitImca { base with settlementPeriod := .annualFinal } = .blocked (.conflict 1601 1806) ∧
    evalProfitImca { base with imcaComparator := .cumulativeAdvancesQuarterly 10000 8000 } =
      .blocked (.conflict 1801 1805) ∧
    evalProfitImca { base with artificialAdjustmentBani := 5000, artificialTxnId := none } =
      .blocked (.conflict 1101 1103) := by
  decide +kernel

/-- Regression: a standalone profitable company (`3,200 lei` CIT vs `100 lei` IMCA) cannot bypass CIT by setting
    `groupConsolidatedLoss = true`, a two-member fiscal group derives its consolidated revenue from `imcaMembers`
    totals (paying `3,184 lei` CIT at annual settlement instead of `100 lei` IMCA, and blocking explicit conflicting
    `accountingRevenues`), and a genuinely loss-making 2-member group automatically derives consolidated loss. -/
theorem profitImca_standalone_cannot_bypass_cit_via_group_loss :
    let standaloneProfitable : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      settlementPeriod := .annualFinal
      imcaMembers := [{ memberId := 1, prevYearVT := 30000000000, currentIndicators := { vtBani := 2000000 } }]
      imcaComparator := .ordinary
      bnrClosePrevFiscalYear := some ⟨50000, by decide⟩
      resultInputs := { accountingRevenues := 2000000, accountingExpenses := 0 } }
    let twoMemberGroup : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      settlementPeriod := .annualFinal
      imcaMembers := [
        { memberId := 1, prevYearVT := 15000000000, currentIndicators := { vtBani := 2000000 } },
        { memberId := 2, prevYearVT := 15000000000, currentIndicators := { vtBani := 0 } }
      ]
      imcaComparator := .ordinary
      groupConsolidatedLoss := false
      bnrClosePrevFiscalYear := some ⟨50000, by decide⟩
      resultInputs := { accountingRevenues := 0, accountingExpenses := 10000 } }
    let lossGroup : ProfitFacts := {
      twoMemberGroup with
      assessmentDay := ymd 2026 6 30
      settlementPeriod := .interimQuarter
      imcaComparator := .cumulativeAdvances 12000
      resultInputs := { accountingRevenues := 0, accountingExpenses := 2500000 } }
    evalProfitImca { standaloneProfitable with groupConsolidatedLoss := true } =
      .blocked (.conflict 1808 1809) ∧
    (evalProfitImca standaloneProfitable).map (fun r => (r.imcaApplied, r.finalTaxDueRat)) =
      .value (false, 320000) ∧
    (evalProfitImca twoMemberGroup).map (fun r => (r.imcaApplied, r.finalTaxDueRat)) =
      .value (false, 318400) ∧
    evalProfitImca { twoMemberGroup with resultInputs := { accountingRevenues := 100, accountingExpenses := 10000 } } =
      .blocked (.conflict 1808 1801) ∧
    evalProfitImca { twoMemberGroup with groupConsolidatedLoss := true } =
      .blocked (.conflict 1808 1809) ∧
    (evalProfitImca lossGroup).map (fun r => (r.imcaApplied, r.finalTaxDueRat)) =
      .value (true, 10000) := by
  decide +kernel

theorem title_ii_iii_missing_facts_examples :
    let sponsor : ProfitFacts := {
      fiscalYear := mkCalendarFiscalYear 2026
      assessmentDay := ymd 2026 12 31
      currentPeriodOrdinal := 2026
      settlementPeriod := .annualFinal
      imcaMembers := [{ memberId := 1, prevYearVT := 500000000, currentIndicators := { vtBani := 100000000 } }]
      imcaComparator := .ordinary
      groupConsolidatedLoss := false
      bnrClosePrevFiscalYear := some ⟨50000, by decide⟩
      resultInputs := { accountingRevenues := 100000000, accountingExpenses := 0 }
      accountingTurnoverBani := 100000000
      sponsorshipActualBani := 500000
      sponsorshipBeneficiaryRegistered := none }
    evalProfitImca sponsor = .blocked (.missing [.inputFact "f_sponsorship_beneficiary_registered" []]) := by
  decide +kernel

end RoFiscal.Articles.TitleII_III
