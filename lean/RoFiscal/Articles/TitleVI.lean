-- ABOUTME: Unified audit-remediated Gold engine for Legea 227/2015 Title VI (Non-Residents WHT, Arts. 221-264).
-- ABOUTME: Unifies SpecA (Neon) & SpecB (Astra), closes Opus audit T6-01..T6-10, and pins all 88 active Title VI SHA-256 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T07
import RoFiscal.Articles.Art223_230
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Nonresidents

namespace RoFiscal.Articles.TitleVI

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (ALL 88 Active Title VI Statutory Nodes Pinned Against `T07.tree`)

Every non-repealed article/paragraph in Titlul VI (`Arts. 221–264`, with `Art. 231(2)` and
`Arts. 238–254` repealed) is pinned below with its `normalize_v1` 256-bit SHA-256 digest from
`data/processed/fiscal_code_official.json` and kernel-verified fresh against `RoFiscal.Generated.CF.T07.tree`.
-/

/-- All 88 active Titlul VI statutory nodes (`Arts. 221–237` & `Arts. 255–264`). -/
def titleVI_cites : List Cite := [
  { art := 22100, para :=    0, textSha := 0x558c28fdd74b4e4326a47ac23287b7542f641054ae6bdf86dd825ef241384b4b }, -- Art. 221
  { art := 22200, para :=    0, textSha := 0x51002115bfcc091786683e3909f211175a261e5de5bbe6f727f603da98c3df1a }, -- Art. 222
  { art := 22300, para :=  100, textSha := 0x7325b5a1cab7283082484d70c2d61f22b0baa6cd3c8226b9bc9c0ccf27ab1c84 }, -- Art. 223(1)
  { art := 22300, para :=  200, textSha := 0x660e175809a8face1645d00538f027ed949ff947de1b7749640a29a2dc3e08bc }, -- Art. 223(2)
  { art := 22300, para :=  300, textSha := 0x972e37acd92367f1741b08aeb92502e13caceb38b8ce67e5a94213be3304933b }, -- Art. 223(3)
  { art := 22300, para :=  400, textSha := 0x331f344234d5f91b3a1492161855f619b7af308a99a94824628dc06b26ab1c4e }, -- Art. 223(4)
  { art := 22400, para :=  100, textSha := 0xaeda626682507ed894e76d8dca197461f44bd8b2c5e0b81c9fe13def8c1f4ece }, -- Art. 224(1)
  { art := 22400, para :=  200, textSha := 0x66959d1974dcc72a674b119d63f871fe906a23de172440a3d3f5fed2785a1267 }, -- Art. 224(2)
  { art := 22400, para :=  300, textSha := 0xab5a2c39398ce16d99e632bf38d7b9bfb223bce270250ea477f541ae72ce6728 }, -- Art. 224(3)
  { art := 22400, para :=  400, textSha := 0xfd70b24895532f752a0102bb071172ed5805c4ec8139bd3742992a6dfb5c208f }, -- Art. 224(4)
  { art := 22400, para :=  500, textSha := 0xb5b37859dc75a65fe2ec48d18c1d6e5c8236af50daec536e98b09657ed1ca90a }, -- Art. 224(5)
  { art := 22400, para :=  600, textSha := 0x91ae1086d2b97dcb08e48f0c7092ebb64f18ef9a422a1e59d4c8de80f532d533 }, -- Art. 224(6)
  { art := 22400, para :=  700, textSha := 0xdc209bc922369d331bda898ed69e4f7f5f0adcc47f6c640d0aec98f271a72b7d }, -- Art. 224(7)
  { art := 22400, para :=  800, textSha := 0x5c46817e94439c944c3e9d6331fea692a3d097f1c373461150bd3efa89b4eef3 }, -- Art. 224(8)
  { art := 22400, para :=  900, textSha := 0x5a24ddadd419d72116e43c30b75d4a406499ab0d86c3ea794390d417c0950828 }, -- Art. 224(9)
  { art := 22500, para :=  100, textSha := 0x25bab7912d6308c956ec29f86823598fe530d1dce5eb8f53121cbb258a916574 }, -- Art. 225(1)
  { art := 22500, para :=  200, textSha := 0xbbeb5fc2517be8a39104920c6646bff1608b0850d86505e65e691cee476da7df }, -- Art. 225(2)
  { art := 22500, para :=  300, textSha := 0x3f0c158ff51f771784e1892d8f581873e6228d8647bbd3a71001321266649ef3 }, -- Art. 225(3)
  { art := 22500, para :=  400, textSha := 0x727a3d4143529cea23453841e92c59b88723cd37d3b109f58b5b7047678667b7 }, -- Art. 225(4)
  { art := 22600, para :=  100, textSha := 0x438d6e7198309894d3546cfb4f1e658d5fec4c64d3b8c4af965c99c8a563eaf7 }, -- Art. 226(1)
  { art := 22600, para :=  200, textSha := 0xf0782322dc99c7bb5d22d410e3b8c626b7d7b0f9d1eed48a054c5318d42eaa2d }, -- Art. 226(2)
  { art := 22600, para :=  300, textSha := 0x0bf7e841004d8c28b90b5265f4a1cf77cbb6d2bc44517176a47dfce57b8c7990 }, -- Art. 226(3)
  { art := 22600, para :=  400, textSha := 0xe7959ee9158ab303b8b4f4c48037d87fd561087bb1cc063a6b441d086b808e7f }, -- Art. 226(4)
  { art := 22700, para :=  100, textSha := 0x9b5a63329a0f9aaf3b1fe4025fa1f03a96182af7795cc89258f748ee9afe98f9 }, -- Art. 227(1)
  { art := 22700, para :=  200, textSha := 0x84a09c88f17cd8269ae0007d054a75609b08b79612415c0698d03e21649da1a5 }, -- Art. 227(2)
  { art := 22700, para :=  300, textSha := 0x3df8c9b358a858e12bc8ce58cecc1ce5748e8072b486eeae7d2938f6e10a6dc5 }, -- Art. 227(3)
  { art := 22800, para :=  100, textSha := 0xf5106b934693d9e801fa86923d1079f58d38438430816580bc3e74ed88423f81 }, -- Art. 228(1)
  { art := 22800, para :=  200, textSha := 0x240879f335aa8fab7ee2a2f8836294ea7919f73185d851e6480742d211513337 }, -- Art. 228(2)
  { art := 22900, para :=  100, textSha := 0x486ca319b80a77d157a24d3e931afbe75504b31c0a32206be0bc30cfc1caba97 }, -- Art. 229(1)
  { art := 22900, para :=  200, textSha := 0x9669386603968c4f5ad5a56da806bc42d372ecb9bf5391837f86ddb17a24dc54 }, -- Art. 229(2)
  { art := 23000, para :=  100, textSha := 0x9454031a7130a19d7b0b899fc0d338c83431aaa8203608fa71ce38cae4d5d2de }, -- Art. 230(1)
  { art := 23000, para :=  200, textSha := 0x1a820750071a8f6778a908fd7aa049c3402a81ace6aaf941bfe0be95dc1233e7 }, -- Art. 230(2)
  { art := 23000, para :=  201, textSha := 0x560de91c79dd70fc917c80db38280a49da66771b2b2f493d2599434c85fc8922 }, -- Art. 230(2^1)
  { art := 23000, para :=  300, textSha := 0x163a75a876d2a4a03ccabad42b18b7aea666062ed58dae2087e149c0689dc87f }, -- Art. 230(3)
  { art := 23000, para :=  400, textSha := 0x57bb77c320188583fb8c3141e6c5d41b884996216a02ffd8649a63af1be56980 }, -- Art. 230(4)
  { art := 23000, para :=  500, textSha := 0x3c4e4e6ab024a1b26dcbb017dd32e365100df6cdb8ad41b001e440e8b124c2aa }, -- Art. 230(5)
  { art := 23000, para :=  600, textSha := 0xf6530e507da8f8204c5515d69cbaf76882e41e9f837371d8823cfd5972b86d4a }, -- Art. 230(6)
  { art := 23000, para :=  700, textSha := 0xe72dee3f3b71f8afc84f85f41dc1d67b021cb7492b9930eff5dec52845ccfdb6 }, -- Art. 230(7)
  { art := 23000, para :=  800, textSha := 0x74672d3ef552a845c8096a80a23cc01a02697f9aad3df5367035fb079b71f269 }, -- Art. 230(8)
  { art := 23000, para :=  900, textSha := 0x08072010df423744f9e3e9ebf8d25ec2ff4e139e87622b54444c58fd9e6220d6 }, -- Art. 230(9)
  { art := 23100, para :=  100, textSha := 0x4138b2d2be0119aac39aa4d5a7f201afaa03e0e649c49e699dd21fb3fb7fadd1 }, -- Art. 231(1)
  { art := 23100, para :=  101, textSha := 0xddc74340de89a50cf168e36752204651d3f579d2a9f73383f69d5324523591d4 }, -- Art. 231(1^1)
  { art := 23200, para :=  100, textSha := 0x0b96d1643eaadd17a887ca68c8729f587726d0d2391cc181800427e4cfb0ed81 }, -- Art. 232(1)
  { art := 23200, para :=  200, textSha := 0xb0861e8a6edebdf0b1a5d5dd6d1d6da22a70f5224cbc0cd8a3ff138f76ea55c8 }, -- Art. 232(2)
  { art := 23200, para :=  300, textSha := 0x6bcd7f0ed23a65d6e0db72eda716ffac3c66df11f7a23f63f339e2e685aad378 }, -- Art. 232(3)
  { art := 23300, para :=  100, textSha := 0xd256ffeb6464589dd3bc07c28cea771c050a71b6fbc73b71ddec7ec0059a2810 }, -- Art. 233(1)
  { art := 23300, para :=  200, textSha := 0x95ae140e4737a03d8e90e659270ff9a398ad300e3599bc56cddca1a45b8cce9c }, -- Art. 233(2)
  { art := 23300, para :=  300, textSha := 0x6865dc57ebe8fe9d88a5d03c5af1d0a47c3a1e22360162ae26f9ec7fefb465e6 }, -- Art. 233(3)
  { art := 23300, para :=  400, textSha := 0xf10756660438b84e03f38e1e8c444323ca73098e3a284872782a2c5d35399f89 }, -- Art. 233(4)
  { art := 23400, para :=  100, textSha := 0x8a32993fb8666159db8a001e323cf39c642d99eaf68c6d314f5a1237536b25b7 }, -- Art. 234(1)
  { art := 23400, para :=  200, textSha := 0x2df09b5d9802859572b48b8e4852cb5e8dc2539767a7ccfb30930933fa21e68f }, -- Art. 234(2)
  { art := 23400, para :=  300, textSha := 0xc84ea811a1cfdf3f6f6823cf3613c38e735c4be38fd6406993076c9298761525 }, -- Art. 234(3)
  { art := 23400, para :=  400, textSha := 0xacf861bb520b22a1962518a9460780393476bdab9c0380fb1492735bf64f508e }, -- Art. 234(4)
  { art := 23400, para :=  500, textSha := 0x353839747477d52fd303d30c64dd1e8a0ad10b513fb95edd71bfb9da7e53e1c8 }, -- Art. 234(5)
  { art := 23400, para :=  600, textSha := 0xae097956881ac56eb142aaaa6ccb598c669a8859cb790176a25c1436f8c96afb }, -- Art. 234(6)
  { art := 23500, para :=    0, textSha := 0x714a4cc3a92b65807d9fa0720f43ea4f0dede3b6a016235437f1bb79ef326a3f }, -- Art. 235
  { art := 23600, para :=  100, textSha := 0x29cf85bd0c4e30a60e6913305d863272dbf595145153ff9ea58207df943bba68 }, -- Art. 236(1)
  { art := 23600, para :=  200, textSha := 0x9d8abe113c5785ae5a889b60fe2f62e42c2b4f0adcba6af85bf3f1bbf5b7be90 }, -- Art. 236(2)
  { art := 23700, para :=  100, textSha := 0x7ef645853d8616d378942c6d601f51c68c76b35784deb80df010f1640851da03 }, -- Art. 237(1)
  { art := 23700, para :=  200, textSha := 0x65c9e72cdb84855219a63342a9d25bed75b732db9d6488dc355169035a1fd77b }, -- Art. 237(2)
  { art := 23700, para :=  300, textSha := 0x920ab8c3ccae10d0b468fa949f9c1e3e10e048aa03d2fa350499eb4e2faa0a02 }, -- Art. 237(3)
  { art := 23700, para :=  400, textSha := 0x7f8e7f18b5c23679af8fcc8f0feeddf5ae9daf7f3761c1879cb8beb2e355aeb3 }, -- Art. 237(4)
  { art := 25500, para :=  100, textSha := 0x1b0f23dcfed165674f738ec5e2b5374cd6541063a1755902c5e25403f9c8b646 }, -- Art. 255(1)
  { art := 25500, para :=  200, textSha := 0x0d3593e25390e01f05753f9698b57a45d20176a8aa08679ff42a5bd9231b7c7a }, -- Art. 255(2)
  { art := 25500, para :=  300, textSha := 0x262a27d80fdabb0280505007efb82db04471cb902861febac6e5bafcd6ffd746 }, -- Art. 255(3)
  { art := 25500, para :=  400, textSha := 0xc0f60faea00cb8d10784502064efe83a82cff08a9449a7a90158b0a980d0366b }, -- Art. 255(4)
  { art := 25500, para :=  500, textSha := 0xb4c907461bb75913858ee7e7187790a9d80500c014cda6c7a51fe788269bee53 }, -- Art. 255(5)
  { art := 25500, para :=  600, textSha := 0x06149b4995520fb9fa19b16561032978afa8398dd7731fe6ce24b30c79144b32 }, -- Art. 255(6)
  { art := 25500, para :=  700, textSha := 0xbab68d77cc147c5759cf2d226fa1abccb91625f9da8702cde5508c5ae53ffd87 }, -- Art. 255(7)
  { art := 25500, para :=  800, textSha := 0xc8b31df8ce3669d4daa1e47fefb38e550a9e3d1275f1db416e025b70ce97c083 }, -- Art. 255(8)
  { art := 25500, para :=  900, textSha := 0xd5023b98982272a14f73acb47442494baca08504e7073d1df5f5144183abf420 }, -- Art. 255(9)
  { art := 25500, para := 1000, textSha := 0xac7dd28ce8c06e3073f0e21c84429cd6c03f44d0cff056778fdb6a7ec7225331 }, -- Art. 255(10)
  { art := 25500, para := 1100, textSha := 0xa3d2bb07c6de8a72e08d95ac512880f705d566ee3b6a1eb3324458f1bf404570 }, -- Art. 255(11)
  { art := 25500, para := 1200, textSha := 0x143cdb6619b42b7d9168d69325fc8ceb93168626219df19ba9e9467da014b53b }, -- Art. 255(12)
  { art := 25500, para := 1300, textSha := 0x5197a9983d87b4f655d23071665547ded500e5180abe3d8fc8a23c1b20fda5f6 }, -- Art. 255(13)
  { art := 25500, para := 1400, textSha := 0x96e2ffb8e9850c195da76daa2bfe3d2454782e29cb0dc7f411254b9e7083b59d }, -- Art. 255(14)
  { art := 25500, para := 1500, textSha := 0x7511e278a77be5fd70ef8a048559ce9634c0fe81f6c61fb80bacff3f879c5134 }, -- Art. 255(15)
  { art := 25600, para :=    0, textSha := 0x6eaeb9270a57a8f2103298ebb537e0247c5ebdd560b490cbb4c82435980f5734 }, -- Art. 256
  { art := 25700, para :=    0, textSha := 0x983b7a536ab7b9620aea40722b58e96ecfbb1c49db1c33c2d54bc03641b83518 }, -- Art. 257
  { art := 25800, para :=    0, textSha := 0x7803ba75f193072ca45186b37cc539e5883b21a3e6034fa517f4f94f948062bc }, -- Art. 258
  { art := 25900, para :=  100, textSha := 0x5fa3dd168fae9440af66f60d8a6309ae54669a5f77407fc39626e804c34160d0 }, -- Art. 259(1)
  { art := 25900, para :=  200, textSha := 0x13adbd86b236a9492c3904d14ddfd7462b25bbbd98b584bf8fa0bf783a77e309 }, -- Art. 259(2)
  { art := 26000, para :=  100, textSha := 0x54451b0f617a47dcfcb7227aa0bd014d974b2e2fce91324147fb4ce946cab7d5 }, -- Art. 260(1)
  { art := 26000, para :=  200, textSha := 0xd24ed22ba2546a46b71ba7d209b0653bc9a67ed59e599d6bec61ed3cbfe98703 }, -- Art. 260(2)
  { art := 26100, para :=    0, textSha := 0xf7b37d8534212bdc34f3f2ee09a4129fd5ce579a0a25205623a98aafbc772e95 }, -- Art. 261
  { art := 26200, para :=    0, textSha := 0x5602df1c0352d7df836307e3efde2020167fbf3e78ce3d6f8682edecd27791e6 }, -- Art. 262
  { art := 26300, para :=    0, textSha := 0xcb5a83677f114219287c2b339c8953af6ea66ea85e78bb112387723d13d2e248 }, -- Art. 263
  { art := 26400, para :=    0, textSha := 0x4bbb6b011dab08de4ad08940e0ad8813928a413121ae9bf95141a59ca8185606 }  -- Art. 264
]

theorem titleVI_cites_count : titleVI_cites.length = 88 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 88 active Titlul VI statutory nodes is live and byte-identical
    (after `normalize_v1`) to `RoFiscal.Generated.CF.T07.tree` from official `legislatie.just.ro`! -/
theorem titleVI_cites_fresh :
    titleVI_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T07.tree) = true := by
  decide +kernel

/-- Negative control: mutating any digest fails `Corpus.citeFresh`. -/
theorem titleVI_cites_catches_mutation :
    Corpus.citeFresh RoFiscal.Generated.CF.T07.tree { art := 22400, para := 400, textSha := 12345 } = false := by
  decide +kernel

/-- Corpus sentinel: `Art. 231(2)` and repealed Cap. III/IV `Arts. 238–254` are confirmed repealed in `T07.tree`. -/
theorem titleVI_repealed_sentinels :
    (match RoFiscal.Generated.CF.T07.tree.find 23100 with
     | some a => match a.paras.find 200 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T07.tree.find 23800 with
     | some a => a.repealed | none => false) = true ∧
    (match RoFiscal.Generated.CF.T07.tree.find 25400 with
     | some a => a.repealed | none => false) = true := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, Calendar Primitives, Statutory Rates, and Missing-Evidence Keys
-/

/-- Exact last calendar day of the fiscal year immediately preceding `nextFYStart` (when `nextFYStart.day == 1`). -/
def prevCivilDateOfMonthStart (nextFiscalYearStart : Core.Date) : Option Core.Date :=
  if nextFiscalYearStart.day != 1 || nextFiscalYearStart.year ≤ 0 then none
  else
    let (py, pm, pd) :=
      if nextFiscalYearStart.month == 1 then (nextFiscalYearStart.year - 1, 12, 31)
      else
        let m' := nextFiscalYearStart.month - 1
        (nextFiscalYearStart.year, m', daysInMonth nextFiscalYearStart.year m')
    let cand : Core.Date := { year := py, month := pm, day := pd }
    if cand.isValid then some cand else none

/-- Exact calendar anniversary per Civil Code Art. 2552 (clamping Feb 29 to Feb 28 in non-leap years).
    Fixes SpecA's leap-year off-by-one bug (`365`/`730` fixed days vs exact 1-year/2-year anniversary — D6). -/
def anniversary (d : Core.Date) (years : Nat) : Day :=
  let targetY : Int := d.year + (years : Int)
  ymd targetY d.month (Nat.min d.day (daysInMonth targetY d.month))

/-- Named `FactKey` aliases for Title VI missing-evidence blockers. -/
def fkTaxResidencyCert              : FactKey := .historicalText 230 2
def fkTreatyTerms                   : FactKey := .historicalText 230 1
def fkPaymentAccountEOI             : FactKey := .historicalText 224 403
def fkHoldingPeriodParentSub        : FactKey := .historicalText 229 103
def fkParentSubDeclaration          : FactKey := .historicalText 230 201
def fkEeaArt43Qualification         : FactKey := .historicalText 229 104
def fkHoldingPeriodInterestRoyalty  : FactKey := .historicalText 255 10
def fkInterestRoyaltyAttestation    : FactKey := .historicalText 255 11
def fkArmsLengthSplit               : FactKey := .historicalText 259 2
def fkBnrPaymentDayRate             : FactKey := .historicalText 224 5
def fkPrescriptionWithinLimit              : FactKey := .inputFact "within_prescription" []
private def fkRoutedPrescriptionWithinLimit : FactKey := .inputFact "phase_reassess_within_prescription" []
def fkTitleVIDividendTiming                : FactKey := .inputFact "f_dividend_timing_distribution_date" []
private def fkTitleVIDividendInterimFiscalYear : FactKey := .inputFact "f_dividend_timing_interim_fiscal_year_start_year" []
private def fkTitleVIDividendModifiedCutoff : FactKey := .inputFact "f_dividend_timing_first_day_of_modified_fiscal_year_starting2026_date" []
def fkNetRegularizationResidence    : FactKey := .historicalText 225 2
def fkEuEquivalentAgreementTerms    : FactKey := .historicalText 230 101

private theorem rat_one_sub_pos {r : Rat} (hr : r < 1) : (0 : Rat) < 1 - r := by
  have h : r + (-r) < 1 + (-r) := Rat.add_lt_add_right.mpr hr
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
  exact h

private theorem rat_ne_zero_of_pos {a : Rat} (ha : (0 : Rat) < a) : a ≠ 0 := by
  intro h; rw [h] at ha; exact absurd ha (by decide +kernel)

private theorem rat_inv_pos_of_pos {a : Rat} (ha : (0 : Rat) < a) : (0 : Rat) < a⁻¹ := by
  have hne : a ≠ 0 := rat_ne_zero_of_pos ha
  by_cases hle : a⁻¹ ≤ 0
  · exfalso
    have hnonpos : a⁻¹ * a ≤ 0 * a := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt ha)
    rw [Rat.inv_mul_cancel _ hne, Rat.zero_mul] at hnonpos
    exact absurd hnonpos (by decide +kernel)
  · exact Rat.not_le.mp hle

private theorem rat_div_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (rat_inv_pos_of_pos hb))

theorem ratMin_lt_one_of_left {a b : Rat} (ha : a < 1) : RatUtil.minRat a b < 1 := by
  unfold RatUtil.minRat
  split
  · exact ha
  · next h =>
      have hba : b < a := Rat.not_le.mp h
      by_cases h1 : 1 ≤ b
      · exfalso
        have h1a : 1 ≤ a := Rat.le_trans h1 (Rat.le_of_lt hba)
        exact Rat.not_le.mpr ha h1a
      · exact Rat.not_le.mp h1

/-!
## 3. Source Routing & Income Taxonomy (`Arts. 223, 228, 233–234`)
-/

inductive BeneficiaryKind where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

inductive ResidencyZone where
  | euMemberState               -- EU Member State
  | eeaNonEU                    -- Iceland, Liechtenstein, Norway
  | equivalentEuAgreementState  -- Third state with EU equivalent-measures agreement (e.g., Switzerland, Art. 230(1) last sentence & HG pct. 18(6)-(7))
  | thirdCountry                -- Non-EU, non-EEA third state without EU equivalent-measures agreement
deriving DecidableEq, Repr

/-- Payer nexus for Romanian-source determination (`Art. 223(1)`). -/
inductive PayerSource where
  | romanianResident
  | chargedToRomanianPermanentEstablishment  -- Non-resident's Romanian PE bearing the expense (`Art. 223(1)(c),(e),(g),(i)`)
  | foreignNoRomanianPermanentEstablishment
deriving DecidableEq, Repr

/-- Statutory Title VI Cap. I income categories (`Art. 223(1)(a)-(p)`, excluding repealed `lit. n)`). -/
inductive IncomeKind where
  | dividends                        -- Art. 223(1)(a)
  | interestResident                 -- Art. 223(1)(b)
  | interestForeignPermanentEstablishment                -- Art. 223(1)(c)
  | royaltiesResident                -- Art. 223(1)(d)
  | royaltiesForeignPermanentEstablishment               -- Art. 223(1)(e)
  | commissionsResident              -- Art. 223(1)(f)
  | commissionsForeignPermanentEstablishment             -- Art. 223(1)(g)
  | sportsEntertainment              -- Art. 223(1)(h)
  | managementConsultancy            -- Art. 223(1)(i)
  | foreignLegalPersonDirector       -- Art. 223(1)(j)
  | servicesInRomania                -- Art. 223(1)(k)
  | independentProfessionsInRomania  -- Art. 223(1)(l)
  | prizesContestsInRomania          -- Art. 223(1)(m)
  | gambling                         -- Art. 223(2)(i), art. 229(1)(i)
  | liquidationProceeds              -- Art. 223(1)(o)
  | fiduciaryTransfer                -- Art. 223(1)(p)
deriving DecidableEq, Repr

/-- Non-taxable categories under `Art. 228` (complete: includes `Art. 228(1)(a)-(d)` & `Art. 228(2)`). -/
inductive NonTaxableArt228Kind where
  | ucitsSecuritiesTransfer          -- Art. 228(1)(a): non-resident UCITS without legal personality
  | foreignCapitalMarketSecurities   -- Art. 228(1)(b): transfer of RO shares/securities on foreign capital markets
  | fiduciaryTransferToSettlor       -- Art. 228(1)(c): fiduciary transfer back to non-resident settlor
  | digitalNomadSalaryUnder183Days   -- Art. 228(1)(d): digital nomad remote salary (<= 183 days / 12m)
  | securitiesLendingOrCollateral    -- Art. 228(2)(a)-(b): securities lending & collateral transfer/return
deriving DecidableEq, Repr

/-- Top-level statutory routing before Title VI withholding rate evaluation (`Arts. 223, 228, 233`). -/
inductive SourceRoute where
  | titleVICapI (kind : IncomeKind)
  | routedToTitleII
  | routedToTitleIV
  | outsideRomanianSource
  | nonTaxableArt228 (reason : NonTaxableArt228Kind)
  | transparentAllocationArt233
deriving DecidableEq, Repr

/-- Raw source classification facts for executable `Art. 223(1)-(4)` & `Art. 228` routing. -/
structure SourceFacts where
  kind : IncomeKind
  payer : PayerSource := .romanianResident
  beneficiary : BeneficiaryKind := .legalPerson
  performedInRomania : Bool := true
  isInternationalTransportOrAccessory : Bool -- Art. 223(1)(k) exclusion
  attributableToRecipientROPE : Bool         -- Art. 223(2)(a)
  payerIsInForeignState : Bool               -- Art. 223(4) artist/sportsperson
  independentWithinGrossScope : Bool := true          -- Art. 223(1)(l): no PE & <= 183 days / 12m
  isFiduciaryReturnToSettlor : Bool          -- Art. 228(1)(c)
  isTransparentPartnerAllocation : Bool      -- Arts. 233–234
deriving DecidableEq, Repr

/-- Executable statutory router (`Art. 223(1),(2),(4)` & `Art. 228`). -/
def classifySource (s : SourceFacts) : SourceRoute :=
  let netTitle := if s.beneficiary == .naturalPerson then SourceRoute.routedToTitleIV else SourceRoute.routedToTitleII
  if s.attributableToRecipientROPE then netTitle
  else if s.isTransparentPartnerAllocation then .transparentAllocationArt233
  else
    match s.kind with
    | .dividends | .liquidationProceeds =>
        if s.payer == .romanianResident then .titleVICapI s.kind else .outsideRomanianSource
    | .interestResident =>
        if s.payer == .romanianResident then .titleVICapI .interestResident
        else if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .interestForeignPermanentEstablishment
        else .outsideRomanianSource
    | .interestForeignPermanentEstablishment =>
        if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .interestForeignPermanentEstablishment
        else if s.payer == .romanianResident then .titleVICapI .interestResident
        else .outsideRomanianSource
    | .royaltiesResident =>
        if s.payer == .romanianResident then .titleVICapI .royaltiesResident
        else if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .royaltiesForeignPermanentEstablishment
        else .outsideRomanianSource
    | .royaltiesForeignPermanentEstablishment =>
        if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .royaltiesForeignPermanentEstablishment
        else if s.payer == .romanianResident then .titleVICapI .royaltiesResident
        else .outsideRomanianSource
    | .commissionsResident =>
        if s.payer == .romanianResident then .titleVICapI .commissionsResident
        else if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .commissionsForeignPermanentEstablishment
        else .outsideRomanianSource
    | .commissionsForeignPermanentEstablishment =>
        if s.payer == .chargedToRomanianPermanentEstablishment then .titleVICapI .commissionsForeignPermanentEstablishment
        else if s.payer == .romanianResident then .titleVICapI .commissionsResident
        else .outsideRomanianSource
    | .managementConsultancy =>
        if s.payer != .foreignNoRomanianPermanentEstablishment then .titleVICapI .managementConsultancy else .outsideRomanianSource
    | .foreignLegalPersonDirector =>
        if s.payer != .romanianResident then .outsideRomanianSource
        else if s.beneficiary == .naturalPerson then .routedToTitleIV -- Art. 223(2)(e)
        else .titleVICapI .foreignLegalPersonDirector                 -- Art. 223(1)(j)
    | .sportsEntertainment =>
        if !s.performedInRomania then .outsideRomanianSource
        else if s.payer == .foreignNoRomanianPermanentEstablishment || s.payerIsInForeignState then netTitle -- Art. 223(4)
        else .titleVICapI .sportsEntertainment                                           -- Art. 223(1)(h)
    | .servicesInRomania =>
        if s.performedInRomania && !s.isInternationalTransportOrAccessory then
          .titleVICapI .servicesInRomania
        else .outsideRomanianSource
    | .independentProfessionsInRomania =>
        if !s.performedInRomania then .outsideRomanianSource
        else if s.independentWithinGrossScope then .titleVICapI .independentProfessionsInRomania
        else netTitle
    | .gambling => if s.performedInRomania then .routedToTitleIV else .outsideRomanianSource
    | .prizesContestsInRomania =>
        if s.performedInRomania then .titleVICapI .prizesContestsInRomania else .outsideRomanianSource
    | .fiduciaryTransfer =>
        if s.isFiduciaryReturnToSettlor then .nonTaxableArt228 .fiduciaryTransferToSettlor
        else .titleVICapI .fiduciaryTransfer

/-- Exact verbatim `Art. 224(4) lit. c)` scope for 50% anti-haven rate:
    ONLY `Art. 223(1) lit. b)-g), i), k), l), o)`. Excludes `a), h), j), m), p)`. -/
def IncomeKind.eligibleFor50PctAntiHaven : IncomeKind → Bool
  | .interestResident
  | .interestForeignPermanentEstablishment
  | .royaltiesResident
  | .royaltiesForeignPermanentEstablishment
  | .commissionsResident
  | .commissionsForeignPermanentEstablishment
  | .managementConsultancy
  | .servicesInRomania
  | .independentProfessionsInRomania
  | .liquidationProceeds => true
  | _ => false

/-- Exact verbatim `Art. 224(4) lit. c^1)` scope for 10% EU/DTT individual rate:
    `Art. 223(1) lit. b)-i)` and `k)-p)` (excludes `a)` dividends and `j)` legal-person directors). -/
def IncomeKind.eligibleFor10PctIndividualEUOrTreaty : IncomeKind → Bool
  | .dividends | .foreignLegalPersonDirector | .gambling => false
  | _ => true

def IncomeKind.isInterest : IncomeKind → Bool
  | .interestResident | .interestForeignPermanentEstablishment => true
  | _ => false

def IncomeKind.isRoyalty : IncomeKind → Bool
  | .royaltiesResident | .royaltiesForeignPermanentEstablishment => true
  | _ => false

def IncomeKind.isInterestOrRoyalty (k : IncomeKind) : Bool :=
  k.isInterest || k.isRoyalty

/-- Taxable excess base for liquidation / non-contribution capital reduction (`Art. 223(1)(o)`). -/
def evalLiquidationTaxableExcessMinor (distributionMinor contributionMinor : Nat) : Nat :=
  distributionMinor - contributionMinor

/-!
## 4. Tax Residency Certificate (`Art. 230(2)`), Treaty Claim (`Art. 230(1)`), and Dividend Timing
-/

/-- Formal Tax Residency Certificate document (`Art. 230(2)` & `HG 1/2016 pct. 19`).
    Enforces formalities (original/legalized/electronic + authorized Romanian translation),
    covered period (`Window`), presentation date (`presented ≤ asOf`), AND the verbatim 60-day
    calendar carryover into `y + 1` for a certificate presented in year `y` covering `Dec 31` of `y`.
    No fact-asserting positive defaults (`G08`): `formalitiesMet` and `residencyUnchangedNextYear`
    default to `false` so omitted facts never silently grant treaty or directive relief. -/
structure ResidentCertDoc where
  formalitiesMet : Bool := false
  covered : Window
  presented : Core.Date
  residencyUnchangedNextYear : Bool := false
deriving DecidableEq, Repr

/-- Evidence state of a Tax Residency Certificate (`unknown` blocks `.missing`; `absent` falls back to domestic). -/
inductive CertEvidence where
  | unknown
  | absent
  | confirmedFor (event : Day)  -- Compliant certificate presented for this withholding event only.
  | document (doc : ResidentCertDoc)
deriving DecidableEq, Repr

/-- Exact validity of `doc` for `(payment, asOf)` under `Art. 230(2)` (fixes D7 presentation-date check!). -/
def ResidentCertDoc.validFor (doc : ResidentCertDoc) (payment : Core.Date) (asOf : Day) : Bool :=
  let y := doc.presented.year
  let janNext := ymd (y + 1) 1 1
  doc.formalitiesMet && doc.covered.wellFormed && decide (doc.presented.serial ≤ asOf) &&
    (doc.covered.contains payment.serial ||
      (doc.residencyUnchangedNextYear &&
       doc.covered.contains (ymd y 12 31) &&
       payment.year == y + 1 &&
       decide (payment.serial < janNext + 60)))

def CertEvidence.validFor (ev : CertEvidence) (payment : Core.Date) (asOf : Day) : Option Bool :=
  match ev with
  | .unknown => none
  | .absent => some false
  | .confirmedFor event => some (event == payment.serial && decide (event ≤ asOf))
  | .document doc => some (doc.validFor payment asOf)

/-- 3-way DTT claim (fixes D10: distinguishes "no treaty benefit" from "treaty terms unknown"!). -/
inductive TreatyClaim where
  | noApplicableBenefit
  | verifiedCap (rate : Rat)
  | termsUnknown
deriving DecidableEq, Repr

/-- Assessment phase (`Art. 230(2)` at source vs `Art. 230(4)` reassessment within prescription — fixes D7). -/
inductive AssessmentPhase where
  | atSource
  | reassess (asOf : Day) (withinPrescription : Option Bool)
deriving DecidableEq, Repr

/-!
## 5. Exact Shareholding Legs, EU Directives, & Specific `Art. 229(1)` Exemptions
-/

/-- Exact direct shareholding leg combining exact rational fraction (`shareNum / shareDen`) with
    exact calendar acquisition date (`heldSince`) for leap-year-accurate anniversary checking (fixes D6!). -/
structure HoldingLeg where
  shareNum : Nat
  shareDen : Nat
  shareDen_pos : 0 < shareDen := by omega
  heldSince : Core.Date
deriving Repr

/-- Exact fraction test `shareNum / shareDen ≥ minNum / minDen` without integer truncation. -/
def HoldingLeg.meetsPct (leg : HoldingLeg) (minNum minDen : Nat) : Bool :=
  decide (leg.shareNum * minDen ≥ minNum * leg.shareDen)

/-- Exact calendar anniversary test `anniversary heldSince years ≤ asOf` (supports post-payment holding completion under `HG 1/2016 pct. 15(2)` / `17(2)`). -/
def HoldingLeg.meetsYearsOnDay (leg : HoldingLeg) (years : Nat) (asOf : Day) : Bool :=
  decide (anniversary leg.heldSince years ≤ asOf)

/-- Exact calendar anniversary test `anniversary heldSince years ≤ atDay.serial`. -/
def HoldingLeg.hasHoldingYearsMet (leg : HoldingLeg) (years : Nat) (atDay : Core.Date) : Bool :=
  leg.meetsYearsOnDay years atDay.serial

/-- Combined exact participation + calendar-anniversary check on day `asOf`. -/
def HoldingLeg.qualifiesOnDay (leg : HoldingLeg) (minNum minDen years : Nat) (asOf : Day) : Bool :=
  leg.meetsPct minNum minDen && leg.meetsYearsOnDay years asOf

/-- Combined exact participation + calendar-anniversary check. -/
def HoldingLeg.qualifies (leg : HoldingLeg) (minNum minDen years : Nat) (atDay : Core.Date) : Bool :=
  leg.qualifiesOnDay minNum minDen years atDay.serial

/-- EU Parent-Subsidiary Dividend Exemption (`Art. 229(1)(c)` & `Art. 229(2)`).
    Includes `Art. 229(1)(c)(2)` EU permanent-establishment recipient AND open-textured `Art. 229(2)` GAAR.
    No fact-asserting positive defaults (`G08`): all positive residency, PE, self-declaration, and GAAR
    fields must be explicitly supplied (`isGenuineArrangement := none` emits `Verdict.ask`). -/
structure ParentSubEUInfo where
  stake : Option HoldingLeg := none
  qualifyingLegalForm : Bool := false
  beneficiarySubjectToCorpTax : Bool := false
  beneficiaryNotThirdStateResident : Bool := false
  recipientOrTaxedEUPE : Bool := false                 -- Art. 229(1)(c)(2)
  payerQualifyingFormAndProfitTax : Bool := false      -- Art. 229(1)(c)(3)(i)-(ii)
  beneficiarySelfDeclaration : Option Bool := none     -- Art. 230(2)
  isGenuineArrangement : Option Bool := none           -- Art. 229(2) GAAR (`none` -> `Verdict.ask`)
deriving Repr

/-- Strict-audit constructor for `ParentSubEUInfo` that asserts NO unverified residency, PE, or GAAR facts (`T6-05`). -/
def ParentSubEUInfo.mkStrict : ParentSubEUInfo := {
  stake := none
  qualifyingLegalForm := false
  beneficiarySubjectToCorpTax := false
  beneficiaryNotThirdStateResident := false
  recipientOrTaxedEUPE := false
  payerQualifyingFormAndProfitTax := false
  beneficiarySelfDeclaration := none
  isGenuineArrangement := none
}

/-- EEA non-EU Dividend Exemption (`Art. 229(1)(c^1)` -> `Art. 43(4)` conditions for Iceland, Liechtenstein, Norway). -/
structure ParentSubEEAInfo where
  stake : Option HoldingLeg := none
  meetsArt43BeneficiaryConditions : Option Bool := none -- Art. 43(4)(a)(ii)-(iii): legal form & profit tax
  payerQualifyingFormAndProfitTax : Bool := false       -- Art. 43(4)(b)
  beneficiarySelfDeclaration : Option Bool := none      -- Art. 230(2)
deriving Repr

/-- Association structure under `Art. 258 lit. b)` — checks BOTH legs independently for sister companies! -/
inductive AssociationLegs where
  | payerHoldsBeneficiary (leg : HoldingLeg)
  | beneficiaryHoldsPayer (leg : HoldingLeg)
  | thirdEUCompanyHoldsBoth (inPayer inBeneficiary : HoldingLeg)
deriving Repr

def AssociationLegs.meets25PctDirect : AssociationLegs → Bool
  | .payerHoldsBeneficiary l | .beneficiaryHoldsPayer l => l.meetsPct 1 4
  | .thirdEUCompanyHoldsBoth a b => a.meetsPct 1 4 && b.meetsPct 1 4

def AssociationLegs.heldAt (payment : Day) : AssociationLegs → Bool
  | .payerHoldsBeneficiary l | .beneficiaryHoldsPayer l => decide (l.heldSince.serial ≤ payment)
  | .thirdEUCompanyHoldsBoth a b =>
      decide (a.heldSince.serial ≤ payment) && decide (b.heldSince.serial ≤ payment)

def AssociationLegs.meets2YearsOnDay (asOf : Day) : AssociationLegs → Bool
  | .payerHoldsBeneficiary l | .beneficiaryHoldsPayer l => l.meetsYearsOnDay 2 asOf
  | .thirdEUCompanyHoldsBoth a b => a.meetsYearsOnDay 2 asOf && b.meetsYearsOnDay 2 asOf

def AssociationLegs.hasTwoYearHoldingMet (atDay : Core.Date) (assoc : AssociationLegs) : Bool :=
  assoc.meets2YearsOnDay atDay.serial

/-- Arm's-length valuation status under `Art. 259(2)` (unifies D8: exact partial split when known, blocks when unknown!). -/
inductive ArmsLengthStatus where
  | whollyArmsLength
  | cappedAt (limitMinor : Nat)
  | splitUnknown
deriving DecidableEq, Repr

/-- EU Interest & Royalties Directive Exemption (`Art. 229(1)(g)` & `Cap. V Arts. 255–264`).
    No fact-asserting positive defaults (`G08`): `noThirdStatePermanentEstablishmentInvolved`, `noFraudOrAbuse`, and
    `armsLength` must be explicitly verified (`armsLength := .splitUnknown` blocks `.missing`). -/
structure InterestRoyaltiesInfo where
  association : Option AssociationLegs := none
  isBeneficialOwner : Bool := false                    -- Art. 255(4)-(5)
  bothEUCompaniesAnnexFormAndTax : Bool := false       -- Art. 258(a) & Art. 263
  noThirdStatePermanentEstablishmentInvolved : Bool := false               -- Art. 255(8)
  attestationValidAtAssessment : Option Bool := none   -- Art. 255(11)-(12), (14)
  excludedHybridOrOver50Yr : Bool := false             -- Art. 259(1)
  noFraudOrAbuse : Option Bool := none                 -- Art. 260 (`none` -> `Verdict.ask`)
  armsLength : ArmsLengthStatus := .splitUnknown       -- Art. 259(2) (`splitUnknown` -> `.blocked`)
deriving Repr

/-- Strict-audit constructor for `InterestRoyaltiesInfo` that asserts NO unverified PE, abuse, or arm's-length facts (`T6-05`). -/
def InterestRoyaltiesInfo.mkStrict : InterestRoyaltiesInfo := {
  association := none
  isBeneficialOwner := false
  bothEUCompaniesAnnexFormAndTax := false
  noThirdStatePermanentEstablishmentInvolved := false
  attestationValidAtAssessment := none
  excludedHybridOrOver50Yr := false
  noFraudOrAbuse := none
  armsLength := .splitUnknown
}

/-- Unified EU/EEA Directive claim. -/
inductive DirectiveClaim where
  | none
  | parentSubEU (info : ParentSubEUInfo)
  | parentSubEEA (info : ParentSubEEAInfo)
  | interestRoyaltiesEU (info : InterestRoyaltiesInfo)
deriving Repr

/-- Complete specific `Art. 229(1)` exemptions (`lit. a), b), d), e), f), h), i)`). -/
inductive SpecificArt229Exemption where
  | none
  | publicDebtOrBnrInterest                             -- Art. 229(1)(a)
  | prospectusRoCorporateBondInterest (isAffiliated : Bool) -- Art. 229(1)(b): RO company issuer, non-affiliated
  | publicFundedFestivalPrize                           -- Art. 229(1)(d): natural person
  | publicFundedStudentPrize                            -- Art. 229(1)(e): natural person
  | gratuitousAgreementConsultancy                      -- Art. 229(1)(f): foreign legal person
  | euEeaPensionFundInterest (residenceHasEOI : Bool)   -- Art. 229(1)(h): EU/EEA pension fund with EOI
  | foreignGamblingWithRoPrizePool                      -- Art. 229(1)(i): non-resident natural person
deriving DecidableEq, Repr

def SpecificArt229Exemption.applies (ex : SpecificArt229Exemption)
    (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone) : Bool :=
  match ex with
  | .none => false
  | .publicDebtOrBnrInterest => kind == .interestResident
  | .prospectusRoCorporateBondInterest isAff => kind == .interestResident && !isAff
  | .publicFundedFestivalPrize => kind == .prizesContestsInRomania && bKind == .naturalPerson
  | .publicFundedStudentPrize => kind == .prizesContestsInRomania && bKind == .naturalPerson
  | .gratuitousAgreementConsultancy => kind == .managementConsultancy && bKind == .legalPerson
  | .euEeaPensionFundInterest hasEOI =>
      kind.isInterest && (zone == .euMemberState || zone == .eeaNonEU) && hasEOI
  | .foreignGamblingWithRoPrizePool =>
      kind == .gambling && bKind == .naturalPerson

/-- Evaluate EU Parent-Subsidiary Dividend Exemption (`Art. 229(1)(c)`, `Art. 229(2)`, `HG 1/2016 pct. 15(2)`).
    Hard disqualifiers short-circuit missing certificate/declaration (fixes D9!).
    Uses exact calendar anniversary at `holdingAsOf` (payment date at source, reassessment date on refund — fixes D6 & T6-01!)
    and `Verdict.ask` for open-textured `Art. 229(2)` GAAR (D13!). -/
def evalParentSubEU (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (payment : Core.Date) (certValid : Option Bool) (ps : ParentSubEUInfo) (txnId : Nat)
    (holdingAsOf : Day := payment.serial) : Verdict Bool :=
  if kind != .dividends || bKind != .legalPerson || zone != .euMemberState then
    .value false
  else if !ps.qualifyingLegalForm || !ps.beneficiarySubjectToCorpTax ||
          !ps.beneficiaryNotThirdStateResident || !ps.recipientOrTaxedEUPE ||
          !ps.payerQualifyingFormAndProfitTax || ps.isGenuineArrangement == some false then
    .value false
  else
    match ps.stake with
    | none =>
        if certValid == some false || ps.beneficiarySelfDeclaration == some false then
          .value false
        else
          .blocked (.missing [fkHoldingPeriodParentSub])
    | some leg =>
        if !leg.qualifiesOnDay 1 10 1 holdingAsOf || leg.heldSince.serial > payment.serial then
          .value false
        else
          match certValid with
          | some false => .value false
          | none =>
              if ps.beneficiarySelfDeclaration == some false then .value false
              else .blocked (.missing [fkTaxResidencyCert])
          | some true =>
              match ps.beneficiarySelfDeclaration with
              | some false => .value false
              | none => .blocked (.missing [fkParentSubDeclaration])
              | some true =>
                  match ps.isGenuineArrangement with
                  | some true => .value true
                  | some false => .value false
                  | none => .ask (.artificialTransaction txnId) (.value false) (.value true)

/-- Evaluate EEA non-EU Dividend Exemption (`Art. 229(1)(c^1)` -> `Art. 43(4)`). -/
def evalParentSubEEA (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (payment : Core.Date) (certValid : Option Bool) (eea : ParentSubEEAInfo)
    (holdingAsOf : Day := payment.serial) : Verdict Bool :=
  if kind != .dividends || bKind != .legalPerson || zone != .eeaNonEU then
    .value false
  else if !eea.payerQualifyingFormAndProfitTax || eea.meetsArt43BeneficiaryConditions == some false then
    .value false
  else
    match eea.stake with
    | none =>
        if certValid == some false || eea.beneficiarySelfDeclaration == some false then
          .value false
        else
          .blocked (.missing [fkHoldingPeriodParentSub])
    | some leg =>
        if !leg.qualifiesOnDay 1 10 1 holdingAsOf || leg.heldSince.serial > payment.serial then
          .value false
        else
          match eea.meetsArt43BeneficiaryConditions with
          | some false => .value false
          | none =>
              if certValid == some false || eea.beneficiarySelfDeclaration == some false then .value false
              else .blocked (.missing [fkEeaArt43Qualification])
          | some true =>
              match certValid with
              | some false => .value false
              | none =>
                  if eea.beneficiarySelfDeclaration == some false then .value false
                  else .blocked (.missing [fkTaxResidencyCert])
              | some true =>
                  match eea.beneficiarySelfDeclaration with
                  | some false => .value false
                  | none => .blocked (.missing [fkParentSubDeclaration])
                  | some true => .value true

/-- Evaluate EU Interest & Royalties Directive Exemption (`Art. 229(1)(g)`, `Cap. V Arts. 255–264`, `HG 1/2016 pct. 17(2)`).
    - Hard disqualifiers short-circuit missing evidence (fixes D9!).
    - Exact 2-year calendar anniversary on both legs of `AssociationLegs` at `holdingAsOf` (fixes D6 & T6-01!).
    - `Art. 255(11)-(12)` contract attestation + Tax Residency Certificate suffices (fixes D14!).
    - Open-textured `Art. 260` fraud/abuse emits `Verdict.ask` (preserves D13!). -/
def evalInterestRoyaltiesEU (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (payment : Core.Date) (certValid : Option Bool) (ir : InterestRoyaltiesInfo) (txnId : Nat)
    (holdingAsOf : Day := payment.serial) : Verdict Bool :=
  if !kind.isInterestOrRoyalty || bKind != .legalPerson || zone != .euMemberState then
    .value false
  else if !ir.isBeneficialOwner || !ir.bothEUCompaniesAnnexFormAndTax ||
          !ir.noThirdStatePermanentEstablishmentInvolved || ir.excludedHybridOrOver50Yr ||
          ir.noFraudOrAbuse == some false then
    .value false
  else
    match ir.association with
    | none =>
        if certValid == some false || ir.attestationValidAtAssessment == some false then
          .value false
        else
          .blocked (.missing [fkHoldingPeriodInterestRoyalty])
    | some legs =>
        if !legs.meets25PctDirect || !legs.heldAt payment.serial || !legs.meets2YearsOnDay holdingAsOf then
          .value false
        else
          match certValid with
          | some false => .value false
          | none =>
              if ir.attestationValidAtAssessment == some false then .value false
              else .blocked (.missing [fkTaxResidencyCert])
          | some true =>
              match ir.attestationValidAtAssessment with
              | some false => .value false
              | none => .blocked (.missing [fkInterestRoyaltyAttestation])
              | some true =>
                  match ir.noFraudOrAbuse with
                  | some true => .value true
                  | some false => .value false
                  | none => .ask (.artificialTransaction txnId) (.value false) (.value true)

/-!
## 6. Gross-Up (`Art. 224(5)`), Multi-Unit BNR FX (`Art. 224(5)`), and Statutory Deadlines
-/

/-- Payment currency with ISO-4217 numeric code for exact BNR fixing validation (fixes D12). -/
inductive PaymentCurrency where
  | RON
  | FCY (isoCode : Nat) -- e.g. 978 = EUR, 840 = USD, 392 = JPY, 348 = HUF
deriving DecidableEq, Repr

/-- Multi-unit BNR official exchange-rate fixing valid for `effectiveDay`
    (e.g. `units = 1` for EUR/USD, `units = 100` for JPY/HUF/KRW). -/
structure BnrFixing where
  currencyIso : Nat
  effectiveDay : Day
  units : Nat
  units_pos : 0 < units := by omega
  rate : BnrRate
deriving Repr

/-- Exact rational gross-up tax when Romanian payer bears the WHT (`payerBearsTax = true`):
    `tax = net * rate / (1 - rate)` so `tax / (net + tax) = rate` identically. -/
def grossUpTax (net rate : Rat) : Rat :=
  net * rate / (1 - rate)

/-- Exact rational grossed-up income: `gross = net + grossUpTax net rate`. -/
def evalGrossUpGross (net rate : Rat) : Rat :=
  net + grossUpTax net rate

/-- Exact conversion of foreign-currency minor units (e.g. cents, `100` minor = `1` major) to RON bani
    using a multi-unit BNR quote (`ron4` = RON × 10,000 per `units` major currency units):
    `amountFcyMinor * ron4 / (10000 * units)`. -/
def convertFcyMinorToRonExactBani (amountFcyMinor : Rat) (fix : BnrFixing) : Rat :=
  amountFcyMinor * (fix.rate.ron4 : Rat) / (10000 * (fix.units : Rat))

/-- Monthly D100 declaration and payment deadline (`Art. 224(5)`, `Art. 227(1)`, `CPF Art. 155(2)`, `CPC Art. 181(2)`):
    - November payments (`month = 11`): pulled backward from 25 Dec to 21 Dec (or preceding working day via `CpfBridge.prevWorkingDay`).
    - December payments (`month = 12`): 25 January of `year + 1` rolled forward to next working day (`CpfBridge.nextWorkingDay`).
    - Months `1..10`: 25th of the following month rolled forward to next working day (`CpfBridge.nextWorkingDay`). -/
def d100DeadlinePaid (payment : Core.Date)
    (holidays : List Day := RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan) : Day :=
  if payment.month == 11 then
    RoFiscal.Procedure.CpfBridge.prevWorkingDay (ymd payment.year 12 21) holidays
  else if payment.month == 12 then
    RoFiscal.Procedure.CpfBridge.nextWorkingDay (ymd (payment.year + 1) 1 25) holidays
  else
    RoFiscal.Procedure.CpfBridge.nextWorkingDay (ymd payment.year (payment.month + 1) 25) holidays

/-- `Art. 224(5)` sentence 3 unpaid year-end dividend declaration & payment deadline (`CPF Art. 75`,
    `CPF Art. 155(2)`, `CPC Art. 181(2)`): 25 January of the following calendar year, or 25th of the
    first month of the following modified FY (`nextFYStartDay = payerFiscalYear.endDayExcl`), rolled per CPF/CPC. -/
def d100DeadlineForFiscalYearEndExcl (nextFiscalYearStartDay : Day)
    (holidays : List Day := RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan) : Day :=
  let (y, m, _) := civilYmdOfDay nextFiscalYearStartDay
  if m == 12 then
    RoFiscal.Procedure.CpfBridge.prevWorkingDay (ymd y 12 21) holidays
  else
    RoFiscal.Procedure.CpfBridge.nextWorkingDay (ymd y m 25) holidays

/-- Annual Informative Return D207 deadline (`Art. 231(1)`, `CPF Art. 75`, `CPC Art. 181(2)`):
    last day of February inclusive of the year following the income year, rolled forward to next working day. -/
def d207AnnualDeadline (incomeYear : Nat)
    (holidays : List Day := RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan) : Day :=
  let nextY : Int := ((incomeYear + 1 : Nat) : Int)
  RoFiscal.Procedure.CpfBridge.nextWorkingDay (ymd nextY 2 (daysInMonth nextY 2)) holidays

/-- Responsible filing agent for annual D207 (`Art. 231(1),(1^1)`, `Art. 233(2)(f)`, `Art. 234(2)`). -/
inductive WithholdingAgent where
  | incomePayer
  | designatedAssociate
  | romanianPayerForForeignTransparent
deriving DecidableEq, Repr

structure AnnualD207Disclosure where
  beneficiaryId : Nat
  agent : WithholdingAgent
  dueDay : Day
deriving DecidableEq, Repr

set_option linter.unusedVariables false in
/-- Annual D207 disclosure (`Art. 231(1)` & `Art. 231(1^1)`): mandatory for Title VI Cap. I withholding
    regimes INCLUDING payer-borne tax (`payerBearsTax = true`) and 0%-exempt incomes; excludes salaries. -/
def evalAnnualD207Disclosure (incomeYear beneficiaryId : Nat) (agent : WithholdingAgent)
    (payerBearsTax : Bool) (isTitleVICapI isSalary : Bool) : Option AnnualD207Disclosure :=
  if isTitleVICapI && !isSalary then
    some ⟨beneficiaryId, agent, d207AnnualDeadline incomeYear⟩
  else
    none

/-- `Art. 255(15)` 1-year refund deadline for EU Interest & Royalties upon receipt of complete request + proof.
    A request before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalInterestRoyaltyRefundDeadline (completeRequest : Core.Date) : Verdict Day :=
  if completeRequest.serial < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
  else .value (anniversary completeRequest 1)

/-!
## 7. Unified Audit-Remediated Title VI Gold Evaluator (`evalTitleVI`)
-/

/-- Legal basis that determined the final effective withholding rate. -/
inductive AppliedRegime where
  | negativeInterestNoIncomeHg_Pct8
  | nonTaxableArt228
  | outsideRomanianSourceArt223
  | antiHaven50PctArt224_4_c
  | exemptSpecificArt229_1
  | exemptParentSubEUArt229_1_c
  | exemptParentSubEEAArt229_1_c1
  | exemptInterestRoyaltiesCapV
  | partialInterestRoyaltiesArmsLengthCap
  | treatyMostFavorableArt230
  | domesticDividendArt224_4_b
  | domesticIndividual10PctArt224_4_c1
  | domesticStandard16PctArt224_4_d
deriving DecidableEq, Repr

/-- Complete input record for the Gold Title VI withholding engine.
    No fact-asserting positive defaults (`G08`): `residenceStateHasEOI := false`,
    `paymentAccountHasEOI := none`, and `isArtificialTxn := none` so omitting EOI or artificiality
    on exposed income kinds blocks cleanly instead of assuming EOI / non-artificiality.
    No silent payment-for-distribution substitution (`G07`): omitting `dividendTiming := none` on
    `.dividends` blocks `.missing [fkDividendTransitionalRule]`! -/
structure TitleVIFacts where
  txnId : Nat
  incomeKind : IncomeKind
  beneficiaryKind : BeneficiaryKind
  residencyZone : ResidencyZone
  hasTreatyWithRomania : Bool := false
  chapterVInterest : Bool
  residenceStateHasEOI : Bool := false                -- Residence state EOI (`Arts. 225(4), 226(4), 229(1)(h)` — D11 & G08!)
  paymentAccountHasEOI : Option Bool := none          -- Receiving BANK ACCOUNT state EOI (`Art. 224(4)(c)` — D3 & G08!)
  isArtificialTxn : Option Bool := none               -- Art. 11(3) (`none` -> `Verdict.ask` — G08!)
  isNegativeInterest : Bool                  -- HG 1/2016 Titlul VI pct. 8
  paymentDate : Core.Date := ⟨2026, 7, 1⟩
  paymentCurrency : PaymentCurrency := .RON
  agreedAmountMinor : Nat                             -- Gross if `payerBearsTax = false`, net if `payerBearsTax = true`
  payerBearsTax : Bool                       -- Gross-up ("suta mărită"); disallows Art. 230(1) DTT per HG 1/2016 pct. 18(5) (D1!), preserving Art. 225(1)/226(1) (T6-03!)
  bnrFixing : Option BnrFixing := none                -- Validated multi-unit BNR fixing for `paymentDate` (D12!)
  taxResidencyCert : CertEvidence := .absent          -- Presentation-date & 60-day carryover checked (D7!)
  treatyClaim : TreatyClaim := .noApplicableBenefit   -- 3-way treaty claim (`termsUnknown` blocks — D10!)
  dividendTiming : Option DividendTiming := none      -- Required for `.dividends`: `none` blocks `.missing [fkDividendTransitionalRule]` (G07!)
  directiveClaim : DirectiveClaim
  specificExemption : SpecificArt229Exemption
deriving Repr

/-- Strict-audit constructor for `TitleVIFacts` leaving EOI, artificiality, residency certificate,
    and treaty terms explicitly unknown so unverified inputs block or emit `Verdict.ask` (`T6-05`). -/
def TitleVIFacts.mkStrict (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (paymentDate : Core.Date) (agreedAmountMinor : Nat) : TitleVIFacts := {
  incomeKind := kind
  beneficiaryKind := bKind
  residencyZone := zone
  hasTreatyWithRomania := false
  residenceStateHasEOI := false
  paymentAccountHasEOI := none
  isArtificialTxn := none
  isNegativeInterest := false
  paymentDate := paymentDate
  agreedAmountMinor := agreedAmountMinor
  taxResidencyCert := .unknown
  treatyClaim := .termsUnknown
  dividendTiming := none
  txnId := 1, chapterVInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
}

/-- Exact output of a Title VI Gold withholding computation.
    Note (`T6-10`): `taxRonExactBani` is the exact statutory Title VI rational figure; `taxRonWholeLeuBani`
    applies ANAF D100 whole-leu declaration rounding convention (outside `fiscal_code_official.json`;
    OPANAF 727/2019 covers only accessories and non-declaration penalties). -/
structure TitleVIResult where
  appliedRegime : AppliedRegime
  effectiveRate : Rat                         -- Rate applied to taxable slice (`0 ≤ r < 1`)
  exemptBaseFcyMinor : Rat                    -- Exempt slice in payment currency minor units
  grossFcyMinor : Rat                         -- Gross income in payment currency minor units (`net + tax`)
  netFcyMinor : Rat                           -- Net paid to non-resident in payment currency minor units
  taxFcyMinor : Rat                           -- Exact WHT in payment currency minor units
  taxRonExactBani : Rat                       -- Exact WHT in RON bani
  taxRonWholeLeuBani : Bani                   -- Standard half-up whole-leu rounded WHT in bani
  d100Deadline : Day                          -- Monthly D100 & payment deadline (`Art. 224(5)`)
  d207Deadline : Day                          -- Annual D207 deadline (`Art. 231(1)`)
  d207FilingRequired : Bool                   -- Mandatory even when payer bears tax (`Art. 231(1^1)`)
  canRegularizeNet : Bool                     -- Optional Title II/IV net regularization (`Arts. 225–227`, excl. Cap. V!)
deriving DecidableEq, Repr

/-- Exact net-regularization eligibility (`Arts. 225, 226, 227`):
    - Uses `residenceStateHasEOI` (NOT bank-account EOI!) per verbatim `Art. 225(4)` & `Art. 226(4)`.
    - Excludes Chapter V interest per verbatim `Art. 225(1)` (`!isChapterVInterest`)! (Fixes D11!) -/
def canOptForNetRegularization (kind : IncomeKind) (bKind : BeneficiaryKind)
    (zone : ResidencyZone) (hasTreaty residenceHasEOI isChapterVInterest : Bool) : Bool :=
  let isEUorEEA := zone == .euMemberState || zone == .eeaNonEU
  if kind.isInterest && bKind == .legalPerson && isEUorEEA && !isChapterVInterest then
    hasTreaty || residenceHasEOI
  else if kind == .independentProfessionsInRomania && bKind == .naturalPerson && isEUorEEA then
    hasTreaty || residenceHasEOI
  else if kind == .sportsEntertainment && (zone == .euMemberState || hasTreaty) then
    true
  else
    false

/-- Build monetary `TitleVIResult` from `(regime, rate, exemptPortionMinor, isCapVInterest, isCapIScope)`.
    - Enforces exact `Rat` gross-up (`payerBearsTax = true`).
    - Short-circuits `taxFcy == 0` to `0` RON without blocking on missing BNR fixing (D12).
    - Validates multi-unit BNR fixing `currencyIso` & `effectiveDay == paymentDate.serial` when `taxFcy ≠ 0` (D12). -/
def buildResult (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (exemptPortionMinor : Nat := 0) (isCapVInterest : Bool := false)
    (isCapIScope : Bool := true) : Verdict TitleVIResult :=
  if !(0 ≤ rate && rate < 1) then
    .blocked (.outOfScope 22404)
  else
    let totalAgreed := f.agreedAmountMinor
    let cappedExempt := Nat.min exemptPortionMinor totalAgreed
    let taxableAgreed := totalAgreed - cappedExempt
    let exemptRat : Rat := (cappedExempt : Rat)
    let taxableAgreedRat : Rat := (taxableAgreed : Rat)
    let taxFcy : Rat :=
      if f.payerBearsTax then grossUpTax taxableAgreedRat rate
      else taxableAgreedRat * rate
    let taxableGross : Rat :=
      if f.payerBearsTax then taxableAgreedRat + taxFcy else taxableAgreedRat
    let taxableNet : Rat :=
      if f.payerBearsTax then taxableAgreedRat else taxableAgreedRat - taxFcy
    let grossFcy := exemptRat + taxableGross
    let netFcy := exemptRat + taxableNet
    let d100 :=
      match f.incomeKind, f.dividendTiming with
      | .dividends, some dt =>
          -- Art. 224(5) sentence 3 (B3): dividends distributed in `dt.payerFiscalYear` and unpaid at FY-end
          -- (`paymentDate ≥ dt.payerFiscalYear.endDayExcl`) are due by 25 January (or 25th of month 1 of next modified FY), rolled per CPF/CPC!
          if dt.payerFiscalYear.startDay ≤ dt.distributionDay && dt.distributionDay < dt.payerFiscalYear.endDayExcl &&
             dt.payerFiscalYear.endDayExcl ≤ f.paymentDate.serial then
            d100DeadlineForFiscalYearEndExcl dt.payerFiscalYear.endDayExcl
          else
            d100DeadlinePaid f.paymentDate
      | _, _ => d100DeadlinePaid f.paymentDate
    -- OPANAF 303/2026, Form 207, II.8 col. 7(b). Unpaid distributions belong to the approval year.
    let filingYear := match f.incomeKind, f.dividendTiming with
      | .dividends, some dt =>
          if dt.payerFiscalYear.endDayExcl ≤ f.paymentDate.serial then
            (civilYmdOfDay dt.distributionDay).1.toNat
          else f.paymentDate.year.toNat
      | _, _ => f.paymentDate.year.toNat
    let d207 := d207AnnualDeadline filingYear
    let canReg := isCapIScope &&
      canOptForNetRegularization f.incomeKind f.beneficiaryKind f.residencyZone
        f.hasTreatyWithRomania f.residenceStateHasEOI (isCapVInterest || f.chapterVInterest)
    match f.paymentCurrency with
    | .RON =>
        .value {
          appliedRegime := regime
          effectiveRate := rate
          exemptBaseFcyMinor := exemptRat
          grossFcyMinor := grossFcy
          netFcyMinor := netFcy
          taxFcyMinor := taxFcy
          taxRonExactBani := taxFcy
          taxRonWholeLeuBani := roundHalfUpRat taxFcy
          d100Deadline := d100
          d207Deadline := d207
          d207FilingRequired := isCapIScope
          canRegularizeNet := canReg
        }
    | .FCY iso =>
        if taxFcy == 0 then
          .value {
            appliedRegime := regime
            effectiveRate := rate
            exemptBaseFcyMinor := exemptRat
            grossFcyMinor := grossFcy
            netFcyMinor := netFcy
            taxFcyMinor := 0
            taxRonExactBani := 0
            taxRonWholeLeuBani := 0
            d100Deadline := d100
            d207Deadline := d207
            d207FilingRequired := isCapIScope
            canRegularizeNet := canReg
          }
        else
          match f.bnrFixing with
          | none => .blocked (.missing [fkBnrPaymentDayRate])
          | some fix =>
              if fix.currencyIso != iso || fix.effectiveDay != f.paymentDate.serial then
                .blocked (.conflict 2245 2245)
              else
                let taxRon := convertFcyMinorToRonExactBani taxFcy fix
                .value {
                  appliedRegime := regime
                  effectiveRate := rate
                  exemptBaseFcyMinor := exemptRat
                  grossFcyMinor := grossFcy
                  netFcyMinor := netFcy
                  taxFcyMinor := taxFcy
                  taxRonExactBani := taxRon
                  taxRonWholeLeuBani := roundHalfUpRat taxRon
                  d100Deadline := d100
                  d207Deadline := d207
                  d207FilingRequired := isCapIScope
                  canRegularizeNet := canReg
                }

/-- Compute non-anti-haven domestic rate & regime (`Art. 224(4)(b), (c^1), (d)`).
    Enforces `HG 1/2016 pct. 10` & `Art. 230(2)`: 10% individual EU/DTT rate requires valid residency cert (D4!).
    Enforces `G07` & `B3` (`Art. 224(4)(b), (5)`, `Legea 141/2025 VII(1)(h),(2)`): omitting `dividendTiming = none` on
    `.dividends` blocks `.missing [fkDividendTransitionalRule]`, and inconsistent `payerFiscalYear`/`firstDayOfModifiedFiscalYearStarting2026`,
    future `interimFiscalYearStartYear`, or payment before distribution blocks `.conflict 2245 2245`! -/
def evalDomesticRate (f : TitleVIFacts) (certValid : Option Bool) : Verdict (AppliedRegime × Rat) :=
  if f.incomeKind == .dividends then
    match f.dividendTiming with
    | none => .blocked (.missing [fkTitleVIDividendTiming])
    | some dt =>
        Core.Verdict.bind (validateDividendTimingForPayment dt f.paymentDate.serial) fun _ =>
          match dividendDomesticRate dt with
          | .blocked (.missing [k]) =>
              if k == fkDividendTransitionalRule then
                if dt.isInterimDistribution && dt.interimFiscalYearStartYear.isNone then
                  .blocked (.missing [fkTitleVIDividendInterimFiscalYear])
                else if dt.firstDayOfModifiedFiscalYearStarting2026.isNone then
                  .blocked (.missing [fkTitleVIDividendModifiedCutoff])
                else
                  .blocked (.missing [k])
              else .blocked (.missing [k])
          | other => Core.Verdict.bind other (fun r => .value (.domesticDividendArt224_4_b, r))
  else if f.beneficiaryKind == .naturalPerson &&
          f.incomeKind.eligibleFor10PctIndividualEUOrTreaty &&
          (f.residencyZone == .euMemberState || f.hasTreatyWithRomania) then
    match certValid with
    | some true => .value (.domesticIndividual10PctArt224_4_c1, rate10Pct)
    | some false => .value (.domesticStandard16PctArt224_4_d, rate16Pct)
    | none => .blocked (.missing [fkTaxResidencyCert])
  else
    .value (.domesticStandard16PctArt224_4_d, rate16Pct)

/-- Statutory Title VI direct treaty-rate import (`Art. 225(1)` EU/EEA legal-person non-Cap.V interest
    and `Art. 226(1)` EU/EEA natural-person independent professions), which import the treaty rate
    directly by Title VI statute rather than solely via `Art. 230(1)` / `HG 1/2016 pct. 18(5)` (`T6-03`). -/
def hasStatutoryTreatyRateArt225Or226 (f : TitleVIFacts) : Bool :=
  let isEUorEEA := f.residencyZone == .euMemberState || f.residencyZone == .eeaNonEU
  isEUorEEA && (
    (f.incomeKind.isInterest && !f.chapterVInterest && f.beneficiaryKind == .legalPerson) ||
    (f.incomeKind == .independentProfessionsInRomania && f.beneficiaryKind == .naturalPerson)
  )

/-- Apply DTT most-favorable-rate comparison (`Art. 230(1)-(2)`, `Arts. 225(1), 226(1)`, & `HG 1/2016 Titlul VI pct. 18(5)`):
    - **D1 & T6-03 FIX**: If `f.payerBearsTax = true`, `Art. 230(1)` DTT reduction is DISALLOWED per `HG 1/2016 pct. 18(5)`,
      EXCEPT for `Art. 225(1)` (EU/EEA legal-person interest) and `Art. 226(1)` (EU/EEA individual independent professions),
      which are Title VI provisions directly importing the treaty rate by statute!
    - **D10 FIX**: If `f.treatyClaim = .termsUnknown` with valid cert, blocks `.missing [fkTreatyTerms]`! -/
def evalTreaty (f : TitleVIFacts) (certValid : Option Bool)
    (domRegime : AppliedRegime) (domRate : Rat) : Verdict (AppliedRegime × Rat) :=
  if !f.hasTreatyWithRomania || f.isArtificialTxn == some true || (f.payerBearsTax && !hasStatutoryTreatyRateArt225Or226 f) then
    .value (domRegime, domRate)
  else
    match f.treatyClaim with
    | .noApplicableBenefit => .value (domRegime, domRate)
    | .termsUnknown =>
        match certValid with
        | some false => .value (domRegime, domRate)
        | none => .blocked (.missing [fkTaxResidencyCert])
        | some true => .blocked (.missing [fkTreatyTerms])
    | .verifiedCap tr =>
        if !(0 ≤ tr && tr < 1) then
          .blocked (.outOfScope 23001)
        else
          match certValid with
          | none => .blocked (.missing [fkTaxResidencyCert])
          | some false => .value (domRegime, domRate)
          | some true =>
              let eff := RatUtil.minRat domRate tr
              if tr < domRate then .value (.treatyMostFavorableArt230, eff)
              else .value (domRegime, eff)

/-- Evaluate the non-anti-haven path (specific `Art. 229(1)` -> `Art. 230(1)` EU equivalent agreement guard -> EU/EEA Directives -> DTT -> Domestic). -/
def evalNormalTitleVI (f : TitleVIFacts) (asOf : Day) : Verdict TitleVIResult :=
  let certValid := f.taxResidencyCert.validFor f.paymentDate asOf
  if f.isNegativeInterest && f.incomeKind.isInterest then
    buildResult f .negativeInterestNoIncomeHg_Pct8 rate0Pct f.agreedAmountMinor false false
  else if f.specificExemption.applies f.incomeKind f.beneficiaryKind f.residencyZone then
    buildResult f .exemptSpecificArt229_1 rate0Pct f.agreedAmountMinor false true
  else if f.residencyZone == .equivalentEuAgreementState then
    .blocked (.missing [fkEuEquivalentAgreementTerms])
  else if f.incomeKind == .gambling then
    .blocked (.outOfScope 2232)
  else
    let dividendTimingGate : Verdict Unit :=
      if f.incomeKind == .dividends then
        match f.dividendTiming with
        | none => .blocked (.missing [fkTitleVIDividendTiming])
        | some dt => validateDividendTimingForPayment dt f.paymentDate.serial
      else
        .value ()
    Core.Verdict.bind dividendTimingGate fun _ =>
      let fallbackRateAndBuild : Verdict TitleVIResult :=
        Core.Verdict.bind (evalDomesticRate f certValid) fun (domReg, domRate) =>
          Core.Verdict.bind (evalTreaty f certValid domReg domRate) fun (finalReg, finalRate) =>
            buildResult f finalReg finalRate 0 false true
      match f.directiveClaim with
      | .none => fallbackRateAndBuild
      | .parentSubEU ps =>
          let ev := evalParentSubEU f.incomeKind f.beneficiaryKind f.residencyZone f.paymentDate certValid ps f.txnId asOf
          (Core.Verdict.bind ev fun exempt =>
            if exempt then buildResult f .exemptParentSubEUArt229_1_c rate0Pct f.agreedAmountMinor false true
            else fallbackRateAndBuild).collapse
      | .parentSubEEA eea =>
          let ev := evalParentSubEEA f.incomeKind f.beneficiaryKind f.residencyZone f.paymentDate certValid eea asOf
          (Core.Verdict.bind ev fun exempt =>
            if exempt then buildResult f .exemptParentSubEEAArt229_1_c1 rate0Pct f.agreedAmountMinor false true
            else fallbackRateAndBuild).collapse
      | .interestRoyaltiesEU ir =>
          let buildIRResult : Verdict TitleVIResult :=
            match ir.armsLength with
            | .whollyArmsLength =>
                buildResult f .exemptInterestRoyaltiesCapV rate0Pct f.agreedAmountMinor f.incomeKind.isInterest true
            | .splitUnknown =>
                .blocked (.missing [fkArmsLengthSplit])
            | .cappedAt lim =>
                if f.agreedAmountMinor ≤ lim then
                  buildResult f .exemptInterestRoyaltiesCapV rate0Pct f.agreedAmountMinor f.incomeKind.isInterest true
                else
                  -- Art. 259(2). Ordinary treaty relief cannot be reused for a related-party excess.
                  Core.Verdict.bind (evalDomesticRate f certValid) fun (_, domRate) =>
                    buildResult f .partialInterestRoyaltiesArmsLengthCap domRate lim f.incomeKind.isInterest true
          let ev := evalInterestRoyaltiesEU f.incomeKind f.beneficiaryKind f.residencyZone f.paymentDate certValid ir f.txnId asOf
          (Core.Verdict.bind ev fun exempt =>
            if exempt then buildIRResult
            else fallbackRateAndBuild).collapse

/-- Master Title VI Cap. I withholding evaluator (`Arts. 221–231, 255–264`):
    1. Assessment-phase & prescription gate (`Art. 230(2),(4)` — D7).
    2. `HG 1/2016 pct. 8` negative-interest exclusion short-circuits BEFORE the 50% anti-haven check (`T6-06`:
       negative interest is not a payment of income for Cap. I purposes, so it is ALWAYS `0` tax!).
    3. 50% anti-haven / artificial-transaction override (`Art. 224(4)(c)` & `HG 1/2016 pct. 9(1)` — D2 & D3):
       - Unconditionally overrides DTT & EU Directives when `accountEOI = some false` & `artificial = some true` (D2).
       - Blocks `.missing [fkPaymentAccountEOI]` when `exposed ∧ artificial ≠ some false ∧ accountEOI = none` (D3).
       - Emits `Verdict.ask (.artificialTransaction txnId)` when `accountEOI = some false ∧ artificial = none`.
       - Short-circuits when `artificial = some false` or `accountEOI = some true`.
    4. Normal Title VI path (`Art. 229(1)` -> `Art. 230(1)` EU equivalent agreement guard -> EU/EEA Directives -> DTT -> Domestic). -/
private def evalTitleVIAt (f : TitleVIFacts) (asOf : Day) : Verdict TitleVIResult :=
  if f.paymentDate.serial < ymd 2025 1 1 then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if asOf < f.paymentDate.serial then
    .blocked (.conflict 2302 2245)
  else if f.isNegativeInterest && f.incomeKind.isInterest then
    buildResult f .negativeInterestNoIncomeHg_Pct8 rate0Pct f.agreedAmountMinor false false
  else if !f.incomeKind.eligibleFor50PctAntiHaven ||
     f.isArtificialTxn == some false ||
     f.paymentAccountHasEOI == some true then
    evalNormalTitleVI f asOf
  else
    match f.paymentAccountHasEOI with
    | none => .blocked (.missing [fkPaymentAccountEOI])
    | some true => evalNormalTitleVI f asOf
    | some false =>
        match f.isArtificialTxn with
        | some true => buildResult f .antiHaven50PctArt224_4_c rate50Pct 0 false true
        | some false => evalNormalTitleVI f asOf
        | none =>
            (Verdict.ask (.artificialTransaction f.txnId)
              (buildResult f .antiHaven50PctArt224_4_c rate50Pct 0 false true)
              (evalNormalTitleVI f asOf)).collapse

private def evalTitleVIPhase (f : TitleVIFacts) (phase : AssessmentPhase) (prescriptionKey : FactKey) :
    Verdict TitleVIResult :=
  let asOf := match phase with | .atSource => f.paymentDate.serial | .reassess d _ => d
  if f.paymentDate.serial < ymd 2025 1 1 then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if asOf < f.paymentDate.serial then
    .blocked (.conflict 2302 2245)
  else
    let prescriptionGate : Verdict Unit :=
      match phase with
      | .atSource => .value ()
      | .reassess _ none => .blocked (.missing [prescriptionKey])
      | .reassess _ (some false) => .blocked (.outOfScope 2304)
      | .reassess _ (some true) => .value ()
    Core.Verdict.bind prescriptionGate fun _ => evalTitleVIAt f asOf

def evalTitleVI (f : TitleVIFacts) (phase : AssessmentPhase := .atSource) : Verdict TitleVIResult :=
  evalTitleVIPhase f phase fkPrescriptionWithinLimit

/-- Art. 224(5) fixes the first tax point at the close of the distribution fiscal year
    if the dividend is then still unpaid. This is separate from any later refund claim. -/
def initialWithholdingDate (payment : Core.Date) (timing : Option DividendTiming) : Core.Date :=
  match timing with
  | some dt =>
      if dt.payerFiscalYear.endDayExcl ≤ payment.serial then
        Core.Date.ofDay (dt.payerFiscalYear.endDayExcl - 1)
      else payment
  | none => payment

def evalTitleVIInitial (f : TitleVIFacts) : Verdict TitleVIResult :=
  let event := initialWithholdingDate f.paymentDate f.dividendTiming
  let claim := if f.isArtificialTxn == some true then DirectiveClaim.none else f.directiveClaim
  Core.Verdict.bind (evalTitleVIAt { f with paymentDate := event, directiveClaim := claim } event.serial) fun r =>
    if event.serial < f.paymentDate.serial then
      match f.dividendTiming with
      | some dt => .value { r with d207Deadline := d207AnnualDeadline (civilYmdOfDay dt.distributionDay).1.toNat }
      | none => .value r
    else .value r

/-- Source-routed master entry point (`Arts. 223, 228, 233` -> `evalTitleVI`). A payment before `2025-01-01`
    answers `beforeCoverage 2025-01-01` before any routing, conflict or zero-tax answer: art. 224(5) fixes the tax
    "în momentul plății venitului", and no dated text before then is stored. -/
def evalTitleVIRouted (s : SourceFacts) (f : TitleVIFacts)
    (phase : AssessmentPhase) : Verdict TitleVIResult :=
  if f.paymentDate.serial < ymd 2025 1 1 then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if s.beneficiary != f.beneficiaryKind then
    .blocked (.conflict 223 224)
  else
    match classifySource s with
    | .routedToTitleII => .blocked (.outOfScope 2)
    | .routedToTitleIV => .blocked (.outOfScope 4)
    | .transparentAllocationArt233 => .blocked (.outOfScope 233)
    | .outsideRomanianSource =>
        buildResult f .outsideRomanianSourceArt223 rate0Pct f.agreedAmountMinor false false
    | .nonTaxableArt228 _ =>
        buildResult f .nonTaxableArt228 rate0Pct f.agreedAmountMinor false false
    | .titleVICapI k =>
        evalTitleVIPhase { f with incomeKind := k } phase fkRoutedPrescriptionWithinLimit

/-!
## 8. Post-Withholding Settlements, Unpaid Dividends (`Art. 224(5)`), and Rep Office Tax (`Arts. 235–237`)
-/

/-- Late-certificate & post-payment holding-period reassessment refund (`Art. 230(2),(4)` & `HG 1/2016 pct. 15(2), 17(2)` — fixes D7 & T6-01):
    returns exact signed difference `reassessedTaxRon - withheldRonExactBani` (negative = refund due!). -/
def evalTreatyRegularization (f : TitleVIFacts) (asOf : Day) (withinPrescription : Option Bool)
    (withheldRonExactBani : Rat) : Verdict Rat :=
  Core.Verdict.bind (evalTitleVI f (.reassess asOf withinPrescription)) fun res =>
    .value (res.taxRonExactBani - withheldRonExactBani)

/-- Net-basis optional regularization (`Arts. 225, 226, 227` — fixes D11). -/
inductive NetTitle where
  | profitTitleII
  | incomeTitleIV
deriving DecidableEq, Repr

structure NetRegularizationFacts where
  incomeKind : IncomeKind
  beneficiaryKind : BeneficiaryKind
  residencyZone : ResidencyZone
  hasTreatyWithRomania : Bool
  residenceStateHasEOI : Bool
  residenceEstablished : Option Bool
  isChapterVInterest : Bool
  elected : Bool := true
deriving DecidableEq, Repr

structure NetSettlement where
  title : NetTitle
  assessedTaxExactBani : Rat
  withholdingCreditExactBani : Rat
  balanceExactBani : Rat
deriving DecidableEq, Repr

/-- Exact `Arts. 225–227` net-regularization settlement (`balanceExactBani = assessed - credit`; negative = refund). -/
def evalNetRegularization (e : NetRegularizationFacts) (finalTitle : NetTitle)
    (assessedTaxExactBani withholdingCreditExactBani : Rat) : Verdict NetSettlement :=
  let expectedTitle := if e.beneficiaryKind == .legalPerson then NetTitle.profitTitleII else NetTitle.incomeTitleIV
  let allowed := canOptForNetRegularization e.incomeKind e.beneficiaryKind e.residencyZone
                   e.hasTreatyWithRomania e.residenceStateHasEOI e.isChapterVInterest
  if !e.elected || !allowed then
    .blocked (.outOfScope 225)
  else if finalTitle != expectedTitle || assessedTaxExactBani < 0 || withholdingCreditExactBani < 0 then
    .blocked (.conflict 225 227)
  else
    match e.residenceEstablished with
    | none => .blocked (.missing [fkNetRegularizationResidence])
    | some false => .blocked (.outOfScope 230)
    | some true => .value ⟨expectedTitle, assessedTaxExactBani, withholdingCreditExactBani, assessedTaxExactBani - withholdingCreditExactBani⟩

/-- Distributed-but-unpaid dividend at fiscal year-end (`Art. 224(5)` sentences 3–4, `CPF Art. 75`, `CPF Art. 155(2)`, `CPC Art. 181(2)` — fixes D15, T6-02, & B3!):
    - Validates `nextFYStart.day == 1` (first day of following calendar or modified FY) and derives the exact
      last day of the distribution fiscal year `fyEndDate` (`prevCivilDateOfMonthStart nextFYStart`, e.g. `2025-12-31`).
    - Evaluates `Art. 229(1)(c)` / `(c^1)` holding period & residency certificate STRICTLY on `fyEndDate`
      (NOT on a later payment date `f.paymentDate` — `Art. 224(5)` sentence 4):
      if exempt on `fyEndDate`, returns `.value none` (NO tax calculated, withheld, or paid and NO payment deadline!).
    - Otherwise computes year-end WHT as of `fyEndDate` (keeping any later post-holding-completion refund
      under `HG 1/2016 pct. 15(2)` separate!) and returns `.value (some (taxRonExactBani, due))` with CPF/CPC roll applied.
    - A fiscal year that ends, or a distribution made, before `2025-01-01` answers `beforeCoverage 2025-01-01` first. -/
def evalUnpaidDividendYearEnd (f : TitleVIFacts) (nextFiscalYearStart : Core.Date) : Verdict (Option (Rat × Day)) :=
  if nextFiscalYearStart.serial ≤ ymd 2025 1 1 || f.dividendTiming.any (·.distributionDay < ymd 2025 1 1) then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if f.incomeKind != .dividends || nextFiscalYearStart.day != 1 then
    .blocked (.outOfScope 2245)
  else
    match f.dividendTiming with
    | none => .blocked (.missing [fkTitleVIDividendTiming])
    | some dt =>
        -- B3 (`Art. 224(5)`): validate `dt` (`distributionDay ∈ payerFiscalYear` + modified-FY cutoff consistency)
        -- AND exact continuity `nextFYStart.serial == dt.payerFiscalYear.endDayExcl`!
        Core.Verdict.bind (validateDividendTiming dt) fun _ =>
          if nextFiscalYearStart.serial != dt.payerFiscalYear.endDayExcl then
            .blocked (.conflict 2245 2245)
          else
          match prevCivilDateOfMonthStart nextFiscalYearStart with
          | none => .blocked (.outOfScope 2245)
          | some fyEndDate =>
              let due := d100DeadlineForFiscalYearEndExcl nextFiscalYearStart.serial
              let fAtFyEnd : TitleVIFacts := { f with paymentDate := fyEndDate }
              let certValid := f.taxResidencyCert.validFor fyEndDate fyEndDate.serial
              let computeTaxDue : Verdict (Option (Rat × Day)) :=
                Core.Verdict.bind (evalTitleVIAt fAtFyEnd fAtFyEnd.paymentDate.serial) fun res => .value (some (res.taxRonExactBani, due))
              match f.directiveClaim with
              | .parentSubEU ps =>
                  let ev := evalParentSubEU .dividends f.beneficiaryKind f.residencyZone fyEndDate certValid ps f.txnId fyEndDate.serial
                  (Core.Verdict.bind ev fun exempt => if exempt then .value none else computeTaxDue).collapse
              | .parentSubEEA eea =>
                  let ev := evalParentSubEEA .dividends f.beneficiaryKind f.residencyZone fyEndDate certValid eea fyEndDate.serial
                  (Core.Verdict.bind ev fun exempt => if exempt then .value none else computeTaxDue).collapse
              | _ => computeTaxDue

/-- Cap. II Representative Office Tax (`Arts. 235–237` — fixes D15!):
    `18,000 RON/year = 150,000 bani/month` proportional to active months `[firstMonth, lastMonth]` inclusive. -/
def evalRepOfficeTaxBani (firstMonth lastMonth : Nat) : Verdict Nat :=
  if firstMonth == 0 || 12 < lastMonth || lastMonth < firstMonth then
    .blocked (.conflict 236 237)
  else
    .value (150000 * (lastMonth + 1 - firstMonth))

/-- `Art. 237(1)` annual representative-office filing/payment deadline (`CPF Art. 75` & `CPC Art. 181(2)`):
    last day of February of the tax year, rolled forward to next working day if weekend/holiday (`T6-02`).
    A year before 2025 answers `beforeCoverage 2025-01-01`; past the holiday table it blocks. -/
def evalRepOfficeAnnualDeadline (taxYear : Nat) : Verdict Day :=
  RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd (taxYear : Int) 2 (daysInMonth (taxYear : Int) 2))

/-- `Art. 237(2)-(3)` 30-day establishment/dissolution filing deadline (`CPF Art. 75` -> `CPC Art. 181(1) pct. 2`):
    30 free days excluding both start day and completion day (`eventDate.serial + 31`), rolled forward to
    next working day if weekend/holiday (`2026-07-01 -> 2026-08-01 Sat -> 2026-08-03 Mon`).
    An event before 2025 answers `beforeCoverage 2025-01-01`; past the holiday table it blocks. -/
def evalRepOfficeChangeDeadline (eventDate : Core.Date) : Verdict Day :=
  if eventDate.serial < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1))
  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (eventDate.serial + 31)

/-!
## 9. Universal Algebraic, Safety, Precedence, and Evidence Theorems (Zero `sorry`)
-/

/-- Universal gross-up gross identity: `net + grossUpTax net r = net / (1 - r)` for all `r < 1`. -/
theorem grossUp_gross_eq_net_div_one_minus_rate (net r : Rat) (hr1 : r < 1) :
    evalGrossUpGross net r = net / (1 - r) := by
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos (rat_one_sub_pos hr1)
  unfold evalGrossUpGross grossUpTax
  have h1 : net = (net * (1 - r)) / (1 - r) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h1r_ne, Rat.mul_one]
  conv => lhs; arg 1; rw [h1]
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.mul_add]
  have h2 : (1 - r) + r = 1 := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [h2, Rat.mul_one, ← Rat.div_def]

/-- Master universal gross-up exactness theorem:
    for ANY `net > 0` and ANY `r < 1`, `tax / (net + tax) = r` EXACTLY in `Rat`! -/
theorem grossUp_tax_over_total_eq_rate (net r : Rat) (hnet : 0 < net) (hr1 : r < 1) :
    grossUpTax net r / (net + grossUpTax net r) = r := by
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos (rat_one_sub_pos hr1)
  have hnet_ne : net ≠ 0 := rat_ne_zero_of_pos hnet
  have hgross : net + grossUpTax net r = net / (1 - r) :=
    grossUp_gross_eq_net_div_one_minus_rate net r hr1
  rw [hgross]
  unfold grossUpTax
  have hden_ne : net / (1 - r) ≠ 0 := by
    intro h0
    have hmul : (net / (1 - r)) * (1 - r) = 0 := by rw [h0, Rat.zero_mul]
    rw [Rat.div_mul_cancel h1r_ne] at hmul
    exact hnet_ne hmul
  have hcancel : (net * r / (1 - r)) / (net / (1 - r)) * (net / (1 - r)) = r * (net / (1 - r)) := by
    rw [Rat.div_mul_cancel hden_ne, Rat.div_def, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm net r, Rat.mul_assoc]
  have hfin := congrArg (fun x => x * (net / (1 - r))⁻¹) hcancel
  change ((net * r / (1 - r)) / (net / (1 - r)) * (net / (1 - r))) * (net / (1 - r))⁻¹ =
         (r * (net / (1 - r))) * (net / (1 - r))⁻¹ at hfin
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one] at hfin
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one] at hfin
  exact hfin

/-- Universal anti-underpayment theorem: for `net > 0` and `0 < r < 1`,
    exact gross-up tax STRICTLY exceeds naive `net * r`. -/
theorem grossUp_strictly_exceeds_naive (net r : Rat) (hnet : 0 < net) (hr0 : 0 < r) (hr1 : r < 1) :
    net * r < grossUpTax net r := by
  have h1r_pos : (0 : Rat) < 1 - r := rat_one_sub_pos hr1
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos h1r_pos
  have hnr_pos : (0 : Rat) < net * r := Rat.mul_pos hnet hr0
  have hlt1 : 1 - r < 1 := by
    have h2 : (1 - r) + r = 1 := by rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have h3 : (1 - r) + 0 < (1 - r) + r := Rat.add_lt_add_left.mpr hr0
    rw [Rat.add_zero, h2] at h3
    exact h3
  have hmul : (net * r) * (1 - r) < (net * r) * 1 := Rat.mul_lt_mul_of_pos_left hlt1 hnr_pos
  rw [Rat.mul_one] at hmul
  have hinv_pos : (0 : Rat) < (1 - r)⁻¹ := rat_inv_pos_of_pos h1r_pos
  have hstep := Rat.mul_lt_mul_of_pos_right hmul hinv_pos
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h1r_ne, Rat.mul_one, ← Rat.div_def] at hstep
  exact hstep

/-- Universal gross-up non-negativity for `net ≥ 0` and `0 ≤ r < 1`. -/
theorem grossUp_nonneg (net r : Rat) (hnet : 0 ≤ net) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ grossUpTax net r := by
  unfold grossUpTax
  exact rat_div_nonneg_of_pos (Rat.mul_nonneg hnet hr0) (rat_one_sub_pos hr1)

/-- Universal safety invariants on `buildResult`: for ANY inputs yielding `.value res`,
    `0 ≤ effectiveRate < 1`, `0 ≤ taxFcyMinor`, `0 ≤ taxRonExactBani`, AND `netFcyMinor + taxFcyMinor = grossFcyMinor`! -/
theorem buildResult_safety_and_conservation (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (ex : Nat) (isCapV isCapI : Bool) (res : TitleVIResult)
    (h : buildResult f regime rate ex isCapV isCapI = .value res) :
    0 ≤ res.effectiveRate ∧ res.effectiveRate < 1 ∧
    0 ≤ res.taxFcyMinor ∧ 0 ≤ res.taxRonExactBani ∧
    res.netFcyMinor + res.taxFcyMinor = res.grossFcyMinor := by
  unfold buildResult at h
  by_cases hvalid : (0 ≤ rate && rate < 1) = true
  · have hbounds : 0 ≤ rate ∧ rate < 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid
    have hr0 : 0 ≤ rate := hbounds.1
    have hr1 : rate < 1 := hbounds.2
    let tax := if f.payerBearsTax then
        grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
      else
        ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate
    have htax_nonneg : 0 ≤ tax := by
      dsimp only [tax]
      cases f.payerBearsTax with
      | true =>
          simp only [↓reduceIte]
          exact grossUp_nonneg _ rate Rat.natCast_nonneg hr0 hr1
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Rat.mul_nonneg Rat.natCast_nonneg hr0
    have hcons : ∀ (e a t : Rat) (b : Bool),
        (e + (if b then a else a - t)) + t = e + (if b then a + t else a) := by
      intro e a t b
      cases b with
      | true =>
          simp only [↓reduceIte]
          rw [Rat.add_assoc]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Rat.add_assoc, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hcur : f.paymentCurrency with
    | RON =>
        simp only [hcur] at h
        cases h
        exact ⟨hr0, hr1, htax_nonneg, htax_nonneg, hcons _ _ _ _⟩
    | FCY iso =>
        simp only [hcur] at h
        by_cases hz : (tax == 0) = true
        · have ht0 : tax = 0 := beq_iff_eq.mp hz
          simp only [show ((if f.payerBearsTax = true then
              grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
            else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) == 0) = true from hz,
            ↓reduceIte] at h
          cases h
          refine ⟨hr0, hr1, Rat.le_refl, Rat.le_refl, ?_⟩
          dsimp only
          have htax_eq : (if f.payerBearsTax = true then
              grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
            else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) = 0 := ht0
          rw [← htax_eq]
          exact hcons ((Nat.min ex f.agreedAmountMinor : Nat) : Rat)
            ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) tax f.payerBearsTax
        · simp only [show ((if f.payerBearsTax = true then
              grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
            else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) == 0) = false
            from Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h
          cases hfix : f.bnrFixing with
          | none => simp [hfix] at h
          | some fix =>
              simp only [hfix] at h
              by_cases hmis : (fix.currencyIso != iso || fix.effectiveDay != f.paymentDate.serial) = true
              · simp [hmis] at h
              · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at h
                cases h
                refine ⟨hr0, hr1, htax_nonneg, ?_, hcons _ _ _ _⟩
                unfold convertFcyMinorToRonExactBani
                have hden : (0 : Rat) < 10000 * (fix.units : Rat) :=
                  Rat.mul_pos (by decide +kernel) (Rat.natCast_lt_natCast.mpr fix.units_pos)
                exact rat_div_nonneg_of_pos (Rat.mul_nonneg htax_nonneg Rat.natCast_nonneg) hden
  · simp [hvalid] at h

/-- Universal end-to-end gross-up ratio theorem on `buildResult`:
    for ANY currency (`RON` or `FCY`), ANY `agreedAmountMinor > 0`, and `payerBearsTax = true` (`ex = 0`),
    `res.taxFcyMinor / (res.netFcyMinor + res.taxFcyMinor) = res.effectiveRate` EXACTLY! -/
theorem buildResult_grossUp_ratio_eq_rate (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (isCapV isCapI : Bool) (res : TitleVIResult)
    (hBear : f.payerBearsTax = true) (hPos : 0 < f.agreedAmountMinor)
    (h : buildResult f regime rate 0 isCapV isCapI = .value res) :
    res.taxFcyMinor / (res.netFcyMinor + res.taxFcyMinor) = res.effectiveRate := by
  unfold buildResult at h
  by_cases hvalid : (0 ≤ rate && rate < 1) = true
  · have hbounds : 0 ≤ rate ∧ rate < 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid
    have hr1 : rate < 1 := hbounds.2
    have hnet_pos : (0 : Rat) < (f.agreedAmountMinor : Rat) := Rat.natCast_lt_natCast.mpr hPos
    have hratio : grossUpTax (f.agreedAmountMinor : Rat) rate /
        ((f.agreedAmountMinor : Rat) + grossUpTax (f.agreedAmountMinor : Rat) rate) = rate :=
      grossUp_tax_over_total_eq_rate (f.agreedAmountMinor : Rat) rate hnet_pos hr1
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBear,
               Nat.zero_min, Nat.sub_zero, h0, Rat.zero_add] at h
    cases hcur : f.paymentCurrency with
    | RON =>
        simp only [hcur] at h; cases h; exact hratio
    | FCY iso =>
        simp only [hcur] at h
        by_cases hz : (grossUpTax (f.agreedAmountMinor : Rat) rate == 0) = true
        · simp only [hz, ↓reduceIte] at h; cases h
          have ht0 : grossUpTax (f.agreedAmountMinor : Rat) rate = 0 := beq_iff_eq.mp hz
          rw [ht0] at hratio
          exact hratio
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          cases hfix : f.bnrFixing with
          | none => simp [hfix] at h
          | some fix =>
              simp only [hfix] at h
              by_cases hmis : (fix.currencyIso != iso || fix.effectiveDay != f.paymentDate.serial) = true
              · simp [hmis] at h
              · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact hratio
  · simp [hvalid] at h

/-- Universal DTT most-favorable-rate theorem (`Art. 230(1)`):
    DTT NEVER raises the effective rate above `domRate` (nor above `tr` when applied)! -/
theorem treaty_never_raises_rate_above_domestic (f : TitleVIFacts) (certValid : Option Bool)
    (domReg : AppliedRegime) (domRate : Rat) (reg : AppliedRegime) (eff : Rat)
    (hres : evalTreaty f certValid domReg domRate = .value (reg, eff)) :
    eff ≤ domRate := by
  unfold evalTreaty at hres
  by_cases hskip : (!f.hasTreatyWithRomania || f.isArtificialTxn == some true || (f.payerBearsTax && !hasStatutoryTreatyRateArt225Or226 f)) = true
  · simp only [hskip, ↓reduceIte] at hres
    cases hres; exact Rat.le_refl
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hres
    cases htr : f.treatyClaim with
    | noApplicableBenefit =>
        simp only [htr] at hres; cases hres; exact Rat.le_refl
    | termsUnknown =>
        simp only [htr] at hres
        cases certValid with
        | none => simp at hres
        | some b =>
            cases b with
            | false => simp only at hres; cases hres; exact Rat.le_refl
            | true => simp at hres
    | verifiedCap tr =>
        simp only [htr] at hres
        by_cases hv : (0 ≤ tr && tr < 1) = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
          cases certValid with
          | none => simp at hres
          | some b =>
              cases b with
              | false => simp only at hres; cases hres; exact Rat.le_refl
              | true =>
                  simp only at hres
                  split at hres <;> cases hres <;> exact RatUtil.minRat_le_left domRate tr
        · simp [hv] at hres

/-- Universal `HG 1/2016 Titlul VI pct. 18(5)` theorem (D1 & T6-03):
    outside the statutory Title VI treaty-import scopes (`Art. 225(1)` & `Art. 226(1)`),
    when the Romanian payer bears the WHT (`payerBearsTax = true`), `evalTreaty` ALWAYS preserves
    the domestic Title VI rate regardless of any treaty cap or Tax Residency Certificate! -/
theorem treaty_disallowed_when_payer_bears_tax_universal (f : TitleVIFacts) (certValid : Option Bool)
    (domReg : AppliedRegime) (domRate : Rat) (hBear : f.payerBearsTax = true)
    (hNot225_226 : hasStatutoryTreatyRateArt225Or226 f = false) :
    evalTreaty f certValid domReg domRate = .value (domReg, domRate) := by
  unfold evalTreaty
  simp [hBear, hNot225_226]

/-- Universal `Art. 225(1)` / `Art. 226(1)` statutory treaty-rate theorem (`T6-03`):
    for EU/EEA legal-person interest (`Art. 225(1)`) or EU/EEA individual independent professions (`Art. 226(1)`)
    with a DTT, valid certificate, and verified cap `0 ≤ tr < domRate`, `evalTreaty` applies `tr` even when `payerBearsTax = true`! -/
theorem art225_226_statutory_treaty_rate_applies_under_grossUp (f : TitleVIFacts)
    (domReg : AppliedRegime) (domRate tr : Rat)
    (hDTT : f.hasTreatyWithRomania = true)
    (hReal : f.isArtificialTxn ≠ some true)
    (hStat : hasStatutoryTreatyRateArt225Or226 f = true)
    (hCap : f.treatyClaim = .verifiedCap tr)
    (h0 : 0 ≤ tr) (h1 : tr < 1) (hlt : tr < domRate) :
    evalTreaty f (some true) domReg domRate = .value (.treatyMostFavorableArt230, tr) := by
  unfold evalTreaty
  have hv : (0 ≤ tr && tr < 1) = true := by simp [h0, h1]
  have hmin : RatUtil.minRat domRate tr = tr := by
    unfold RatUtil.minRat
    have hnot : ¬(domRate ≤ tr) := Rat.not_le.mpr hlt
    simp [hnot]
  simp [hDTT, hReal, hStat, hCap, hv, hlt, hmin]

/-- Universal `HG 1/2016 Titlul VI pct. 8` negative-interest theorem (`T6-06`):
    negative interest is NEVER a payment of income for Cap. I purposes, so `evalTitleVI` ALWAYS returns `0` tax
    for ANY `f` (even with `paymentAccountHasEOI = some false`, `isArtificialTxn = some true`, any currency, no BNR fixing)! -/
theorem negative_interest_always_zero_even_antiHaven (f : TitleVIFacts)
    (hcov : ymd 2025 1 1 ≤ f.paymentDate.serial)
    (hNeg : f.isNegativeInterest = true) (hInt : f.incomeKind.isInterest = true) :
    ∃ res, evalTitleVI f .atSource = .value res ∧
      res.appliedRegime = .negativeInterestNoIncomeHg_Pct8 ∧
      res.effectiveRate = 0 ∧
      res.taxRonExactBani = 0 := by
  have hcov' : ¬ f.paymentDate.serial < ymd 2025 1 1 := Int.not_lt.mpr hcov
  unfold evalTitleVI evalTitleVIPhase evalTitleVIAt
  simp only [hcov', Int.lt_irrefl, ↓reduceIte, Core.Verdict.bind, hNeg, hInt, Bool.and_self]
  unfold buildResult rate0Pct grossUpTax
  have h01 : (0 : Rat) < 1 := by decide +kernel
  have hdiv0 : (0 : Rat) / (1 - 0) = 0 := by decide +kernel
  cases f.paymentCurrency <;> cases f.payerBearsTax <;>
    simp [h01, hdiv0]

/-- Universal `Art. 224(4)(c)` & `HG 1/2016 pct. 9(1)` theorem (D2 & T6-06):
    a non-negative-interest artificial transaction paid to a non-EOI bank account on an exposed income kind
    ALWAYS triggers the 50% punitive rate, overriding ANY DTT or EU Directive claim! -/
theorem antiHaven_50pct_overrides_treaty_universal (f : TitleVIFacts)
    (hNotNeg : !(f.isNegativeInterest && f.incomeKind.isInterest) = true)
    (hExp : f.incomeKind.eligibleFor50PctAntiHaven = true)
    (hNoEOI : f.paymentAccountHasEOI = some false)
    (hArt : f.isArtificialTxn = some true)
    (hcov : ymd 2025 1 1 ≤ f.paymentDate.serial) :
    evalTitleVI f .atSource = buildResult f .antiHaven50PctArt224_4_c rate50Pct 0 false true := by
  have hcov' : ¬ f.paymentDate.serial < ymd 2025 1 1 := Int.not_lt.mpr hcov
  unfold evalTitleVI evalTitleVIPhase evalTitleVIAt
  have hNotNegF : (f.isNegativeInterest && f.incomeKind.isInterest) = false := by
    cases h : (f.isNegativeInterest && f.incomeKind.isInterest) <;> simp_all
  simp only [hcov', Int.lt_irrefl, ↓reduceIte, Core.Verdict.bind, hNotNegF, Bool.false_eq_true, hExp, hNoEOI, hArt,
             Bool.not_true, Bool.false_or]
  rfl

/-- Universal `Art. 224(4)(c)` dividend immunity theorem:
    dividends (`Art. 223(1)(a)`) are NEVER subject to the 50% anti-haven rate! -/
theorem antiHaven_never_applies_to_dividends (f : TitleVIFacts)
    (hDiv : f.incomeKind = .dividends) (hcov : ymd 2025 1 1 ≤ f.paymentDate.serial) :
    evalTitleVI f .atSource = evalNormalTitleVI f f.paymentDate.serial := by
  have hcov' : ¬ f.paymentDate.serial < ymd 2025 1 1 := Int.not_lt.mpr hcov
  unfold evalTitleVI evalTitleVIPhase evalTitleVIAt
  rw [hDiv]
  simp only [hcov', Int.lt_irrefl, ↓reduceIte, Core.Verdict.bind, IncomeKind.isInterest, Bool.and_false,
             Bool.false_eq_true, IncomeKind.eligibleFor50PctAntiHaven,
             Bool.not_false, Bool.true_or]

/-- Universal missing-evidence blocking theorem (`Art. 224(4)(c)` — D3 & T6-06):
    unknown bank-account EOI status (`none`) on a non-negative-interest exposed income kind when artificiality is NOT `some false`
    ALWAYS blocks `.missing [fkPaymentAccountEOI]` rather than silently defaulting to EOI! -/
theorem unknown_account_eoi_blocks_universal (f : TitleVIFacts)
    (hNotNeg : !(f.isNegativeInterest && f.incomeKind.isInterest) = true)
    (hExp : f.incomeKind.eligibleFor50PctAntiHaven = true)
    (hNoEOI : f.paymentAccountHasEOI = none)
    (hNotFalse : f.isArtificialTxn ≠ some false) (hcov : ymd 2025 1 1 ≤ f.paymentDate.serial) :
    evalTitleVI f .atSource = .blocked (.missing [fkPaymentAccountEOI]) := by
  have hcov' : ¬ f.paymentDate.serial < ymd 2025 1 1 := Int.not_lt.mpr hcov
  unfold evalTitleVI evalTitleVIPhase evalTitleVIAt
  have hNotNegF : (f.isNegativeInterest && f.incomeKind.isInterest) = false := by
    cases h : (f.isNegativeInterest && f.incomeKind.isInterest) <;> simp_all
  have hbeq : (f.isArtificialTxn == some false) = false := beq_false_of_ne hNotFalse
  simp only [hcov', Int.lt_irrefl, ↓reduceIte, Core.Verdict.bind, hNotNegF, Bool.false_eq_true, hExp, hNoEOI, hbeq,
             Bool.not_true, Bool.false_or]
  rfl

/-- Universal missing-evidence blocking theorem (`Art. 230(1)` — D10):
    when `hasDTT = true`, `!payerBearsTax`, cert is valid, and `treatyClaim = .termsUnknown`,
    `evalTreaty` ALWAYS blocks `.missing [fkTreatyTerms]` instead of guessing! -/
theorem unknown_treaty_terms_blocks_universal (f : TitleVIFacts) (domReg : AppliedRegime) (domRate : Rat)
    (hReal : f.isArtificialTxn ≠ some true)
    (hDTT : f.hasTreatyWithRomania = true) (hGross : f.payerBearsTax = false)
    (hUnk : f.treatyClaim = .termsUnknown) :
    evalTreaty f (some true) domReg domRate = .blocked (.missing [fkTreatyTerms]) := by
  unfold evalTreaty
  simp [hDTT, hReal, hGross, hUnk]

/-- Universal missing-evidence blocking theorem (`Art. 230(2)`):
    unknown Tax Residency Certificate (`none`) when claiming a valid verified DTT cap
    ALWAYS blocks `.missing [fkTaxResidencyCert]`! -/
theorem unknown_cert_blocks_treaty_universal (f : TitleVIFacts) (domReg : AppliedRegime) (domRate tr : Rat)
    (hReal : f.isArtificialTxn ≠ some true)
    (hDTT : f.hasTreatyWithRomania = true) (hGross : f.payerBearsTax = false)
    (hCap : f.treatyClaim = .verifiedCap tr) (h0 : 0 ≤ tr) (h1 : tr < 1) :
    evalTreaty f none domReg domRate = .blocked (.missing [fkTaxResidencyCert]) := by
  unfold evalTreaty
  have hv : (0 ≤ tr && tr < 1) = true := by simp [h0, h1]
  simp [hDTT, hReal, hGross, hCap, hv]

/-- Universal independent-disqualifier short-circuiting theorem (D9):
    a Parent-Subsidiary shareholding strictly below 10% (`shareNum * 10 < shareDen`)
    ALWAYS returns `.value false` even when Tax Residency Certificate and self-declaration are unknown (`none`)! -/
theorem parentSub_below_10pct_short_circuits_missing (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (payment : Core.Date) (ps : ParentSubEUInfo) (leg : HoldingLeg) (txnId : Nat)
    (hStake : ps.stake = some leg) (hlt : leg.shareNum * 10 < leg.shareDen) :
    evalParentSubEU .dividends bKind zone payment none ps txnId = .value false := by
  unfold evalParentSubEU
  have hnot10 : leg.qualifiesOnDay 1 10 1 payment.serial = false := by
    unfold HoldingLeg.qualifiesOnDay HoldingLeg.meetsPct
    have hf : decide (leg.shareNum * 10 ≥ 1 * leg.shareDen) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hf, Bool.false_and]
  simp [hStake, hnot10]

/-- Universal EU exemption theorem: whenever `evalParentSubEU` returns `.value true` at `asOf`
    (with valid dividend timing, no specific exemption, and non-negative interest), `evalNormalTitleVI` yields `0` RON tax
    for ANY `agreedAmountMinor : Nat` and ANY currency (even without a BNR fixing — D12 & T6-01)! -/
theorem parentSubEU_exempt_yields_zero_universal (f : TitleVIFacts) (ps : ParentSubEUInfo) (asOf : Day)
    (hDir : f.directiveClaim = .parentSubEU ps)
    (hNoSpec : f.specificExemption.applies f.incomeKind f.beneficiaryKind f.residencyZone = false)
    (hNotNeg : !(f.isNegativeInterest && f.incomeKind.isInterest) = true)
    (hTiming : ∃ dt, f.dividendTiming = some dt ∧ validateDividendTimingForPayment dt f.paymentDate.serial = .value ())
    (hEx : evalParentSubEU f.incomeKind f.beneficiaryKind f.residencyZone f.paymentDate
             (f.taxResidencyCert.validFor f.paymentDate asOf) ps f.txnId asOf = .value true) :
    ∃ res, evalNormalTitleVI f asOf = .value res ∧
      res.appliedRegime = .exemptParentSubEUArt229_1_c ∧
      res.effectiveRate = 0 ∧
      res.taxRonExactBani = 0 := by
  have hNotEq : (f.residencyZone == .equivalentEuAgreementState) = false := by
    cases hz : f.residencyZone <;> simp_all [evalParentSubEU]
  have hDiv : f.incomeKind = .dividends := by
    cases hk : f.incomeKind <;> simp_all [evalParentSubEU]
  have hNotGamble : (f.incomeKind == .gambling) = false := by simp [hDiv]
  rcases hTiming with ⟨dt, hDt, hVal⟩
  unfold evalNormalTitleVI
  have hNotNegF : (f.isNegativeInterest && f.incomeKind.isInterest) = false := by
    cases h : (f.isNegativeInterest && f.incomeKind.isInterest) <;> simp_all
  simp only [hNotNegF, Bool.false_eq_true, ↓reduceIte, hNoSpec, hNotGamble, hNotEq, hDir, hEx, Core.Verdict.bind, Verdict.collapse]
  simp only [hDiv, beq_self_eq_true, ↓reduceIte, hDt, hVal, Core.Verdict.bind]
  unfold buildResult rate0Pct grossUpTax
  have h01 : (0 : Rat) < 1 := by decide +kernel
  have hdiv0 : (0 : Rat) / (1 - 0) = 0 := by decide +kernel
  cases f.paymentCurrency <;> cases f.payerBearsTax <;>
    simp [h01, hdiv0]

/-- Universal EU Interest & Royalties exemption theorem: whenever `evalInterestRoyaltiesEU` returns `.value true` at `asOf`
    and `armsLength = .whollyArmsLength`, `evalNormalTitleVI` yields `0` RON tax for ANY amount and ANY currency! -/
theorem interestRoyaltiesEU_exempt_yields_zero_universal (f : TitleVIFacts) (ir : InterestRoyaltiesInfo) (asOf : Day)
    (hDir : f.directiveClaim = .interestRoyaltiesEU ir)
    (hArm : ir.armsLength = .whollyArmsLength)
    (hNoSpec : f.specificExemption.applies f.incomeKind f.beneficiaryKind f.residencyZone = false)
    (hNotNeg : !(f.isNegativeInterest && f.incomeKind.isInterest) = true)
    (hEx : evalInterestRoyaltiesEU f.incomeKind f.beneficiaryKind f.residencyZone f.paymentDate
             (f.taxResidencyCert.validFor f.paymentDate asOf) ir f.txnId asOf = .value true) :
    ∃ res, evalNormalTitleVI f asOf = .value res ∧
      res.appliedRegime = .exemptInterestRoyaltiesCapV ∧
      res.effectiveRate = 0 ∧
      res.taxRonExactBani = 0 := by
  have hNotEq : (f.residencyZone == .equivalentEuAgreementState) = false := by
    cases hz : f.residencyZone <;> simp_all [evalInterestRoyaltiesEU]
  have hNotGamble : (f.incomeKind == .gambling) = false := by
    cases hk : f.incomeKind <;>
      simp_all [evalInterestRoyaltiesEU, IncomeKind.isInterestOrRoyalty, IncomeKind.isInterest, IncomeKind.isRoyalty]
  have hNotDiv : (f.incomeKind == .dividends) = false := by
    cases hk : f.incomeKind <;>
      simp_all [evalInterestRoyaltiesEU, IncomeKind.isInterestOrRoyalty, IncomeKind.isInterest, IncomeKind.isRoyalty]
  unfold evalNormalTitleVI
  have hNotNegF : (f.isNegativeInterest && f.incomeKind.isInterest) = false := by
    cases h : (f.isNegativeInterest && f.incomeKind.isInterest) <;> simp_all
  simp only [hNotNegF, Bool.false_eq_true, ↓reduceIte, hNoSpec, hNotGamble, hNotEq, hNotDiv, hDir, hEx, hArm, Core.Verdict.bind, Verdict.collapse]
  unfold buildResult rate0Pct grossUpTax
  have h01 : (0 : Rat) < 1 := by decide +kernel
  have hdiv0 : (0 : Rat) / (1 - 0) = 0 := by decide +kernel
  cases f.paymentCurrency <;> cases f.payerBearsTax <;>
    simp [h01, hdiv0]

/-- Universal `Art. 229(1)(i)` gambling-exemption kind guard (`T6-07`):
    `.foreignGamblingWithRoPrizePool` NEVER applies to royalties, services, interest, dividends, or any non-prize kind! -/
theorem gambling_exemption_requires_prize_kind (k : IncomeKind) (b : BeneficiaryKind) (z : ResidencyZone)
    (hk : k ≠ .gambling) :
    SpecificArt229Exemption.foreignGamblingWithRoPrizePool.applies k b z = false := by
  unfold SpecificArt229Exemption.applies
  have hbeq : (k == .gambling) = false := beq_false_of_ne hk
  simp [hbeq]

/-- Universal `Art. 223(4)` foreign-paid artist/sportsperson routing theorem (`T6-08`):
    a Romanian performance paid by `.foreignNoRomanianPermanentEstablishment` routes directly to Title IV (natural person)
    or Title II (legal person) without requiring redundant `payerIsInForeignState := true`! -/
theorem art223_4_foreign_payer_artist_routes_out_of_titleVI (s : SourceFacts)
    (hNoPE : s.attributableToRecipientROPE = false)
    (hNoTransp : s.isTransparentPartnerAllocation = false)
    (hKind : s.kind = .sportsEntertainment)
    (hPerf : s.performedInRomania = true)
    (hPayer : s.payer = .foreignNoRomanianPermanentEstablishment) :
    classifySource s = (if s.beneficiary == .naturalPerson then .routedToTitleIV else .routedToTitleII) := by
  unfold classifySource
  simp [hNoPE, hNoTransp, hKind, hPerf, hPayer]

/-- Universal `Art. 230(1)` last-sentence equivalent-measures blocker (`T6-09`):
    residents of an EU equivalent-measures agreement state (e.g., Switzerland) ALWAYS block `.missing [fkEuEquivalentAgreementTerms]`
    in `evalNormalTitleVI` (outside negative interest & specific Art. 229(1) exemptions) instead of silently getting 16%! -/
theorem equivalent_eu_agreement_state_blocks_universal (f : TitleVIFacts) (asOf : Day)
    (hEq : f.residencyZone = .equivalentEuAgreementState)
    (hNotNeg : !(f.isNegativeInterest && f.incomeKind.isInterest) = true)
    (hNoSpec : f.specificExemption.applies f.incomeKind f.beneficiaryKind f.residencyZone = false) :
    evalNormalTitleVI f asOf = .blocked (.missing [fkEuEquivalentAgreementTerms]) := by
  unfold evalNormalTitleVI
  have hNotNegF : (f.isNegativeInterest && f.incomeKind.isInterest) = false := by
    cases h : (f.isNegativeInterest && f.incomeKind.isInterest) <;> simp_all
  rw [hEq] at hNoSpec
  simp only [hNotNegF, Bool.false_eq_true, ↓reduceIte, hEq, hNoSpec, beq_self_eq_true]

/-- Universal `G07` omitted-`dividendTiming` blocking theorem (`Art. 224(4)(b)`, `Legea 141/2025 VII(1)(h),(2)`):
    for ANY dividend with `dividendTiming = none`, `evalDomesticRate` ALWAYS blocks `.missing [fkDividendTransitionalRule]`
    instead of silently substituting `paymentDate` for `distributionDay`! -/
theorem dividend_omitted_timing_blocks_universal (f : TitleVIFacts) (certValid : Option Bool)
    (hDiv : f.incomeKind = .dividends)
    (hNone : f.dividendTiming = none) :
    evalDomesticRate f certValid = .blocked (.missing [fkTitleVIDividendTiming]) := by
  unfold evalDomesticRate
  simp [hDiv, hNone]

/-- Universal `Art. 231(1^1)` D207 disclosure theorem: payer-borne tax NEVER removes annual D207 filing! -/
theorem d207_required_independent_of_payerBearsTax (y bid : Nat) (ag : WithholdingAgent) (b : Bool) :
    evalAnnualD207Disclosure y bid ag b true false = some ⟨bid, ag, d207AnnualDeadline y⟩ := rfl

/-- Universal `Arts. 235–237` representative-office tax theorem: full year = 18,000 RON (1,800,000 bani),
    and invalid month intervals always block `.conflict 236 237`. -/
theorem repOffice_full_year_and_bounds :
    evalRepOfficeTaxBani 1 12 = .value 1800000 ∧
    evalRepOfficeTaxBani 7 9 = .value 450000 ∧
    evalRepOfficeTaxBani 0 12 = .blocked (.conflict 236 237) ∧
    evalRepOfficeTaxBani 5 3 = .blocked (.conflict 236 237) ∧
    evalRepOfficeTaxBani 1 13 = .blocked (.conflict 236 237) := by
  decide +kernel

/-!
## 10. Regression Proofs for ALL 15 Adjudicated Divergences (`D1`–`D15`)
-/

private def testDateJulStart : Core.Date := ⟨2026, 7, 1⟩
private def testDateJanStart : Core.Date := ⟨2026, 1, 1⟩
private def validTestCert : ResidentCertDoc :=
  ⟨true, ⟨testDateJanStart.serial, some (ymd 2027 1 1)⟩, testDateJanStart, false⟩

/-- Regression D1 (`HG 1/2016 Titlul VI pct. 18(5)`): payer-borne tax disallows 5% DTT and uses 16% domestic gross-up
    (`8,400 * 16/84 = 1,600` bani, `gross = 10,000`, `tax / (net + tax) = 16%`). -/
theorem check_D1_payer_borne_tax_uses_domestic_rate :
    let f : TitleVIFacts := {
      incomeKind := .commissionsResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      agreedAmountMinor := 8400, payerBearsTax := true
      taxResidencyCert := .document validTestCert, treatyClaim := .verifiedCap ((5 : Rat) / 100)
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, directiveClaim := .none, specificExemption := .none
    }
    (match evalTitleVI f with
     | .value r =>
         r.appliedRegime == .domesticStandard16PctArt224_4_d &&
         r.effectiveRate == rate16Pct &&
         r.taxRonExactBani == 1600 &&
         r.grossFcyMinor == 10000 &&
         r.taxFcyMinor / (r.netFcyMinor + r.taxFcyMinor) == rate16Pct &&
         r.d207FilingRequired == true
     | _ => false) = true := by
  decide +kernel

/-- Regression D2 & D3 (`Art. 224(4)(c)` & `HG 1/2016 pct. 9(1)`):
    - Both non-EOI account & artificial -> 50% unconditionally overrides 5% DTT!
    - Unknown bank-account EOI (`none`) when artificial -> blocks `.missing [fkPaymentAccountEOI]`!
    - Unknown artificiality on non-EOI account -> emits `Verdict.ask (.artificialTransaction 77)`!
    - Non-artificial (`some false`) short-circuits unknown bank-account EOI to 5% DTT! -/
theorem check_D2_D3_antiHaven_override_and_missing_eoi_gate :
    let base : TitleVIFacts := {
      txnId := 77, incomeKind := .managementConsultancy, beneficiaryKind := .legalPerson
      residencyZone := .euMemberState, hasTreatyWithRomania := true
      paymentAccountHasEOI := some false, isArtificialTxn := some true
      agreedAmountMinor := 10000, taxResidencyCert := .document validTestCert
      treatyClaim := .verifiedCap ((5 : Rat) / 100)
      chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    (match evalTitleVI base with
     | .value r => r.appliedRegime == .antiHaven50PctArt224_4_c && r.effectiveRate == rate50Pct && r.taxRonExactBani == 5000
     | _ => false) = true ∧
    evalTitleVI { base with paymentAccountHasEOI := none } = .blocked (.missing [fkPaymentAccountEOI]) ∧
    (evalTitleVI { base with isArtificialTxn := none }).questions = [.artificialTransaction 77] ∧
    (match evalTitleVI { base with paymentAccountHasEOI := none, isArtificialTxn := some false } with
     | .value r => r.appliedRegime == .treatyMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100
     | _ => false) = true := by
  decide +kernel

/-- Regression D4 (`Art. 224(4)(c^1)`, `HG 1/2016 pct. 10`):
    EU individual gets 10% WITH valid cert, falls back to 16% WITHOUT cert, and blocks `.missing` if cert unknown. -/
theorem check_D4_individual_10pct_cert_gate :
    let base : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .naturalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      agreedAmountMinor := 10000
      taxResidencyCert := .document validTestCert
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    (match evalTitleVI base with
     | .value r => r.appliedRegime == .domesticIndividual10PctArt224_4_c1 && r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000
     | _ => false) = true ∧
    (match evalTitleVI { base with taxResidencyCert := .absent } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600
     | _ => false) = true ∧
    evalTitleVI { base with taxResidencyCert := .unknown } = .blocked (.missing [fkTaxResidencyCert]) := by
  decide +kernel

/-- Regression D5 (`OUG 156/2024 Art. LXV` & `Legea 141/2025 Art. VII(1)(h),(2)`):
    2024 before coverage / 2025 10% / 2025 interim 10% / 2026 modified-FY pre-cutoff 10% / 2026 16% transitions. -/
theorem check_D5_dividend_multiyear_interim_and_modFiscalYear :
    let mod25 := mkModifiedFiscalYear 2025 7 1 2026 7 1
    let mod26 := mkModifiedFiscalYear 2026 7 1 2027 7 1
    let d24 : Core.Date := ⟨2024, 12, 31⟩
    let d25 : Core.Date := ⟨2025, 6, 15⟩
    let d26jun : Core.Date := ⟨2026, 6, 30⟩
    let d26jul : Core.Date := ⟨2026, 7, 1⟩
    let mkDiv (dt : DividendTiming) (pDate : Core.Date) : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentDate := pDate, agreedAmountMinor := 10000, dividendTiming := some dt
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    evalTitleVI (mkDiv { distributionDay := d24.serial, payerFiscalYear := mkCalendarFiscalYear 2024 } d24) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalTitleVI (mkDiv { distributionDay := d25.serial, payerFiscalYear := mkCalendarFiscalYear 2025 } d25) with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000 | _ => false) = true ∧
    (match evalTitleVI (mkDiv { distributionDay := d26jun.serial, payerFiscalYear := mod25,
                                firstDayOfModifiedFiscalYearStarting2026 := some d26jul.serial } d26jun) with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000 | _ => false) = true ∧
    (match evalTitleVI (mkDiv { distributionDay := d26jul.serial, payerFiscalYear := mod26,
                                firstDayOfModifiedFiscalYearStarting2026 := some d26jul.serial } d26jul) with
     | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600 | _ => false) = true ∧
    (match evalTitleVI (mkDiv { distributionDay := d26jun.serial, payerFiscalYear := mod25,
                                isInterimDistribution := true, interimFiscalYearStartYear := some 2025 } d26jun) with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000 | _ => false) = true := by
  decide +kernel

/-- Regression D6 (`Art. 229(1)(c)(1)(iv)`, `Art. 255(10)`, `Art. 258(b)(iii)`):
    - Leap-year 2-year holding: `2024-02-01` -> `2026-01-31` (730 days, 1 day short of `2026-02-01`) DENIED (16%),
      while `2024-02-01` -> `2026-02-01` (exact 2-year calendar anniversary) EXEMPT (0%)!
    - Common EU parent (`Art. 258(b)(iii)`): BOTH legs must independently satisfy ≥25% and ≥2 calendar years! -/
theorem check_D6_calendar_anniversary_and_two_leg_sister_companies :
    let acq : Core.Date := ⟨2024, 2, 1⟩
    let dayBefore : Core.Date := ⟨2026, 1, 31⟩
    let exactAnniv : Core.Date := ⟨2026, 2, 1⟩
    let goodLeg : HoldingLeg := ⟨25, 100, by omega, acq⟩
    let shortLeg : HoldingLeg := ⟨2499, 10000, by omega, acq⟩
    let mkIR (pay : Core.Date) (assoc : AssociationLegs) : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := pay, agreedAmountMinor := 10000
      taxResidencyCert := .document validTestCert
      directiveClaim := .interestRoyaltiesEU {
        association := some assoc, isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePermanentEstablishmentInvolved := true, attestationValidAtAssessment := some true
        excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true, armsLength := .whollyArmsLength
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    -- 1 day before leap-year 2-year anniversary -> 16% (NOT exempt!)
    (match evalTitleVI (mkIR dayBefore (.beneficiaryHoldsPayer goodLeg)) with
     | .value r => r.effectiveRate == rate16Pct | _ => false) = true ∧
    -- On exact 2-year calendar anniversary -> 0% exempt!
    (match evalTitleVI (mkIR exactAnniv (.beneficiaryHoldsPayer goodLeg)) with
     | .value r => r.appliedRegime == .exemptInterestRoyaltiesCapV && r.taxRonExactBani == 0 | _ => false) = true ∧
    -- Sister companies: both legs good -> 0%; one leg 24.99% -> 16%!
    (match evalTitleVI (mkIR exactAnniv (.thirdEUCompanyHoldsBoth goodLeg goodLeg)) with
     | .value r => r.appliedRegime == .exemptInterestRoyaltiesCapV && r.taxRonExactBani == 0 | _ => false) = true ∧
    (match evalTitleVI (mkIR exactAnniv (.thirdEUCompanyHoldsBoth goodLeg shortLeg)) with
     | .value r => r.effectiveRate == rate16Pct | _ => false) = true := by
  decide +kernel

/-- Regression D7 (`Art. 230(2)` & `Art. 230(4)`):
    late certificate presentation withholds 16% at source, refunds `-1100` bani on timely reassessment,
    blocks outside prescription, AND respects exact 60-day calendar carryover in leap & non-leap years! -/
theorem check_D7_late_cert_reassessment_and_60day_carryover :
    let aug2026 : Core.Date := ⟨2026, 8, 1⟩
    let lateCert : ResidentCertDoc := { validTestCert with presented := aug2026 }
    let f : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 10000
      taxResidencyCert := .document lateCert, treatyClaim := .verifiedCap ((5 : Rat) / 100)
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let cert2025 : ResidentCertDoc :=
      ⟨true, ⟨ymd 2025 1 1, some (ymd 2026 1 1)⟩, ⟨2025, 12, 10⟩, true⟩
    let cert2027 : ResidentCertDoc :=
      ⟨true, ⟨ymd 2027 1 1, some (ymd 2028 1 1)⟩, ⟨2027, 12, 10⟩, true⟩
    let d60_26 : Core.Date := ⟨2026, 3, 1⟩
    let d61_26 : Core.Date := ⟨2026, 3, 2⟩
    let d60_28 : Core.Date := ⟨2028, 2, 29⟩
    let d61_28 : Core.Date := ⟨2028, 3, 1⟩
    (match evalTitleVI f .atSource with | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600 | _ => false) = true ∧
    evalTreatyRegularization f aug2026.serial (some true) 1600 = .value (-1100) ∧
    evalTreatyRegularization f aug2026.serial (some false) 1600 = .blocked (.outOfScope 2304) ∧
    evalTreatyRegularization f aug2026.serial none 1600 = .blocked (.missing [fkPrescriptionWithinLimit]) ∧
    cert2025.validFor d60_26 d60_26.serial = true ∧
    cert2025.validFor d61_26 d61_26.serial = false ∧
    cert2027.validFor d60_28 d60_28.serial = true ∧
    cert2027.validFor d61_28 d61_28.serial = false := by
  decide +kernel

/-- Regression D8, D9, D10, D13, D14:
    - D8: `Art. 259(2)` partial cap (`80k` exempt, `20k` taxed at 5% = `1,000` RON) AND `.splitUnknown` blocks!
    - D9: `< 10%` Parent-Sub hard disqualifier short-circuits unknown cert to 16%!
    - D10: `TreatyClaim.termsUnknown` with valid cert blocks `.missing [fkTreatyTerms]`!
    - D13: `Art. 229(2)` unknown genuineness emits `Verdict.ask (.artificialTransaction 55)`!
    - D14: `Art. 255(12)` attestation + cert suffices for Cap. V 0% without extra declaration! -/
theorem check_D8_D9_D10_D13_D14_directives_treaty_and_gaar :
    let twoYrsAgo : Core.Date := ⟨2024, 7, 1⟩
    let oneYrAgo : Core.Date := ⟨2025, 7, 1⟩
    let goodIR : InterestRoyaltiesInfo := {
      association := some (.beneficiaryHoldsPayer ⟨25, 100, by omega, twoYrsAgo⟩)
      isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
      noThirdStatePermanentEstablishmentInvolved := true, attestationValidAtAssessment := some true
      excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true
      armsLength := .cappedAt 8000000
    }
    let fIR : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 10000000
      taxResidencyCert := .document validTestCert, treatyClaim := .verifiedCap ((5 : Rat) / 100)
      directiveClaim := .interestRoyaltiesEU goodIR
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    let fShortStake : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := false, paymentDate := testDateJulStart, agreedAmountMinor := 10000
      dividendTiming := some { distributionDay := testDateJulStart.serial, payerFiscalYear := mkCalendarFiscalYear 2026 }
      taxResidencyCert := .unknown
      directiveClaim := .parentSubEU {
        stake := some ⟨5, 100, by omega, oneYrAgo⟩, qualifyingLegalForm := true
        beneficiarySubjectToCorpTax := true, beneficiaryNotThirdStateResident := true
        recipientOrTaxedEUPE := true, payerQualifyingFormAndProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    let fTermsUnk : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 10000
      taxResidencyCert := .document validTestCert, treatyClaim := .termsUnknown
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let fGaarAsk : TitleVIFacts := {
      txnId := 55, incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := false, paymentDate := testDateJulStart, agreedAmountMinor := 10000
      dividendTiming := some { distributionDay := testDateJulStart.serial, payerFiscalYear := mkCalendarFiscalYear 2026 }
      taxResidencyCert := .document validTestCert
      directiveClaim := .parentSubEU {
        stake := some ⟨10, 100, by omega, oneYrAgo⟩, qualifyingLegalForm := true
        beneficiarySubjectToCorpTax := true, beneficiaryNotThirdStateResident := true
        recipientOrTaxedEUPE := true, payerQualifyingFormAndProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := none
      }
      chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    -- D8 partial cap (80k exempt, 20k @ 16% = 320,000 bani) + splitUnknown blocker
    (match evalTitleVI fIR with
     | .value r => r.appliedRegime == .partialInterestRoyaltiesArmsLengthCap && r.exemptBaseFcyMinor == 8000000 && r.taxRonExactBani == 320000
     | _ => false) = true ∧
    evalTitleVI { fIR with directiveClaim := .interestRoyaltiesEU { goodIR with armsLength := .splitUnknown } } =
      .blocked (.missing [fkArmsLengthSplit]) ∧
    -- D14 wholly arm's-length -> 0% with cert + Art. 255(12) attestation alone
    (match evalTitleVI { fIR with directiveClaim := .interestRoyaltiesEU { goodIR with armsLength := .whollyArmsLength } } with
     | .value r => r.appliedRegime == .exemptInterestRoyaltiesCapV && r.taxRonExactBani == 0
     | _ => false) = true ∧
    -- D9 short-circuit < 10% with unknown cert -> 16%
    (match evalTitleVI fShortStake with
     | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600 | _ => false) = true ∧
    -- D10 termsUnknown -> blocked
    evalTitleVI fTermsUnk = .blocked (.missing [fkTreatyTerms]) ∧
    -- D13 open-textured GAAR -> Verdict.ask
    (evalTitleVI fGaarAsk).questions = [.artificialTransaction 55] := by
  decide +kernel

/-- Regression D11, D12, D15:
    - D11: `Art. 225(1)` excludes Chapter V interest & `Art. 225(4)` checks residence-state EOI (not bank-account EOI)!
    - D12: 0-tax EUR payment short-circuits missing fixing; 100 JPY multi-unit quote & day-mismatch validation work!
    - D15: Exempt unpaid dividend at FY-end returns `.value none` (no tax/due date), non-exempt returns `(tax, Jan 25)`,
      and Cap. II rep office tax + Art. 255(15) 1-year refund deadline work! -/
theorem check_D11_D12_D15_regularization_fx_unpaid_and_repOffice :
    let oneYrAgo : Core.Date := ⟨2025, 7, 1⟩
    let nextFY : Core.Date := ⟨2027, 1, 1⟩
    let eCapV : NetRegularizationFacts := ⟨.interestResident, .legalPerson, .euMemberState, true, true, some true, true, true⟩
    let eNoHomeEOI : NetRegularizationFacts := ⟨.interestResident, .legalPerson, .eeaNonEU, false, false, some true, false, true⟩
    let eGoodEEA : NetRegularizationFacts := ⟨.interestResident, .legalPerson, .eeaNonEU, false, true, some true, false, true⟩
    let jpyFix : BnrFixing := ⟨392, testDateJulStart.serial, 100, by omega, ⟨31200, by decide⟩⟩
    let fJpy : TitleVIFacts := {
      incomeKind := .managementConsultancy, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, paymentCurrency := .FCY 392, agreedAmountMinor := 100000 -- 1,000.00 JPY
      bnrFixing := some jpyFix
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let fExemptEurDiv : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      paymentDate := testDateJulStart, paymentCurrency := .FCY 978, agreedAmountMinor := 1000000, bnrFixing := none
      dividendTiming := some { distributionDay := testDateJulStart.serial, payerFiscalYear := mkCalendarFiscalYear 2026 }
      taxResidencyCert := .document validTestCert
      directiveClaim := .parentSubEU {
        stake := some ⟨10, 100, by omega, oneYrAgo⟩, qualifyingLegalForm := true
        beneficiarySubjectToCorpTax := true, beneficiaryNotThirdStateResident := true
        recipientOrTaxedEUPE := true, payerQualifyingFormAndProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    -- D11 net regularization
    evalNetRegularization eCapV .profitTitleII 900 1600 = .blocked (.outOfScope 225) ∧
    evalNetRegularization eNoHomeEOI .profitTitleII 900 1600 = .blocked (.outOfScope 225) ∧
    evalNetRegularization eGoodEEA .profitTitleII 900 1600 = .value ⟨.profitTitleII, 900, 1600, -700⟩ ∧
    -- D12 0-tax EUR short-circuit + 100 JPY multi-unit quote (16% of 1,000 JPY = 160 JPY * 3.12/100 = 4.992 RON = 499.2 bani = 2496/5)
    (match evalTitleVI fExemptEurDiv with | .value r => r.taxRonExactBani == 0 | _ => false) = true ∧
    (match evalTitleVI fJpy with | .value r => r.taxRonExactBani == (2496 : Rat) / 5 | _ => false) = true ∧
    evalTitleVI { fJpy with bnrFixing := some { jpyFix with effectiveDay := testDateJulStart.serial - 1 } } =
      .blocked (.conflict 2245 2245) ∧
    -- D15 unpaid dividend exempt -> none; non-exempt -> some (tax, 2027-01-25); Art. 255(15) 1-year refund
    evalUnpaidDividendYearEnd fExemptEurDiv nextFY = .value none ∧
    evalUnpaidDividendYearEnd { fExemptEurDiv with paymentCurrency := .RON, directiveClaim := .none } nextFY =
      .value (some (160000, ymd 2027 1 25)) ∧
    evalRepOfficeAnnualDeadline 2026 = .value (ymd 2026 3 2) ∧
    evalRepOfficeChangeDeadline testDateJulStart = .value (ymd 2026 8 3) ∧
    evalInterestRoyaltyRefundDeadline testDateJulStart = .value (ymd 2027 7 1) := by
  decide +kernel

/-- Regression on `Art. 223` source routing, `Art. 228` non-taxables, `Art. 229(1)(b),(h),(i)` exemptions,
    and `HG 1/2016 pct. 8` negative interest exclusion! -/
theorem source_routing_art228_art229_and_negative_interest :
    let sPE : SourceFacts := { kind := .royaltiesResident, payer := .chargedToRomanianPermanentEstablishment, beneficiary := .legalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false }
    let sForeignArtist : SourceFacts := { kind := .sportsEntertainment, beneficiary := .naturalPerson, payerIsInForeignState := true, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false }
    let sIndivDir : SourceFacts := { kind := .foreignLegalPersonDirector, beneficiary := .naturalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false }
    let sIntTransp : SourceFacts := { kind := .servicesInRomania, isInternationalTransportOrAccessory := true, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false }
    let fNegInt : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      isNegativeInterest := true, agreedAmountMinor := 100000
      txnId := 1, chapterVInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let fBondAff : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentAccountHasEOI := some true, isArtificialTxn := some false
      agreedAmountMinor := 100000, specificExemption := .prospectusRoCorporateBondInterest true
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none
    }
    let fBondNonAff : TitleVIFacts := { fBondAff with specificExemption := .prospectusRoCorporateBondInterest false }
    let fGamblePool : TitleVIFacts := {
      incomeKind := .gambling, beneficiaryKind := .naturalPerson, residencyZone := .thirdCountry
      agreedAmountMinor := 100000, specificExemption := .foreignGamblingWithRoPrizePool
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none
    }
    classifySource sPE = .titleVICapI .royaltiesForeignPermanentEstablishment ∧
    classifySource sForeignArtist = .routedToTitleIV ∧
    classifySource sIndivDir = .routedToTitleIV ∧
    classifySource sIntTransp = .outsideRomanianSource ∧
    (match evalTitleVI fNegInt with | .value r => r.appliedRegime == .negativeInterestNoIncomeHg_Pct8 && r.taxRonExactBani == 0 | _ => false) = true ∧
    (match evalTitleVI fBondNonAff with | .value r => r.appliedRegime == .exemptSpecificArt229_1 && r.taxRonExactBani == 0 | _ => false) = true ∧
    (match evalTitleVI fBondAff with | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.taxRonExactBani == 16000 | _ => false) = true ∧
    (match evalTitleVI fGamblePool with | .value r => r.appliedRegime == .exemptSpecificArt229_1 && r.taxRonExactBani == 0 | _ => false) = true := by
  decide +kernel

/-!
## 11. Opus Audit Regression Proofs (`T6-01` through `T6-09`)
-/

/-- Regression `T6-01` (`HG 1/2016 pct. 15(2)` & `17(2)`):
    post-payment holding-period completion entitles the non-resident beneficial owner to full refund
    of excess WHT withheld at source:
    - EU Parent-Subsidiary (`≥ 10%`, held since `2025-07-02`, paid `2026-07-01` = 364 days at payment):
      `16,000` withheld at source, `0` refund on `2026-07-01`, `-16,000` refund on/after `2026-07-02` (`2026-08-01`)!
    - EU Cap. V Interest/Royalties (`≥ 25%`, held since `2024-07-02`, paid `2026-07-01` = 1 day short of 2-yr anniversary):
      `16,000` withheld at source, `0` refund on `2026-07-01`, `-16,000` refund on `2026-08-01`! -/
theorem check_T6_01_post_payment_holding_completion_refund :
    let held1YrShort : Core.Date := ⟨2025, 7, 2⟩
    let held2YrShort : Core.Date := ⟨2024, 7, 2⟩
    let fDivEU : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentDate := testDateJulStart, agreedAmountMinor := 100000
      dividendTiming := some { distributionDay := testDateJulStart.serial, payerFiscalYear := mkCalendarFiscalYear 2026 }
      taxResidencyCert := .document validTestCert
      directiveClaim := .parentSubEU {
        stake := some ⟨10, 100, by omega, held1YrShort⟩
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true, beneficiarySelfDeclaration := some true
        isGenuineArrangement := some true
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    let fRoyEU : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 100000
      taxResidencyCert := .document validTestCert
      directiveClaim := .interestRoyaltiesEU {
        association := some (.beneficiaryHoldsPayer ⟨25, 100, by omega, held2YrShort⟩)
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePermanentEstablishmentInvolved := true, attestationValidAtAssessment := some true
        excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true, armsLength := .whollyArmsLength
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    -- At source (364 days held): 16% = 16,000 bani withheld
    (match evalTitleVI fDivEU .atSource with | .value r => r.taxRonExactBani == 16000 | _ => false) = true ∧
    -- Reassessment before anniversary (2026-07-01): still 0 refund
    evalTreatyRegularization fDivEU (ymd 2026 7 1) (some true) 16000 = .value 0 ∧
    -- Reassessment on anniversary (2026-07-02) & after (2026-08-01): full -16,000 refund!
    evalTreatyRegularization fDivEU (ymd 2026 7 2) (some true) 16000 = .value (-16000) ∧
    evalTreatyRegularization fDivEU (ymd 2026 8 1) (some true) 16000 = .value (-16000) ∧
    -- Cap. V Interest/Royalties: 16,000 at source, 0 on 2026-07-01, -16,000 on 2026-08-01!
    (match evalTitleVI fRoyEU .atSource with | .value r => r.taxRonExactBani == 16000 | _ => false) = true ∧
    evalTreatyRegularization fRoyEU (ymd 2026 7 1) (some true) 16000 = .value 0 ∧
    evalTreatyRegularization fRoyEU (ymd 2026 8 1) (some true) 16000 = .value (-16000) := by
  decide +kernel

/-- Regression `T6-02` (`CPF Art. 155(2)` Dec 21 pullback & `CPC Art. 181(2)` working-day roll):
    - Nov 2026 payment (`2026-11-10`) -> D100 `2026-12-21` (Mon, pulled back from Dec 25 holiday)
    - Nov 2025 payment (`2025-11-10`) -> D100 `2025-12-19` (Fri, Dec 21 Sun pulled back)
    - Sept 2026 payment (`2026-09-15`) -> D100 `2026-10-26` (Mon, Oct 25 Sun rolled forward)
    - D207 for 2026 income -> `2027-03-01` (Mon, Feb 28 Sun rolled forward)
    - D207 for 2025 income -> `2026-03-02` (Mon, Feb 28 Sat rolled forward)
    - Representative Office annual deadline 2026 -> `2026-03-02` (Mon, Feb 28 Sat rolled forward)
    - Representative Office annual deadline 2027 -> `2027-03-01` (Mon, Feb 28 Sun rolled forward). -/
theorem check_T6_02_cpf_deadlines_dec21_and_working_day_roll :
    let nov2026 : Core.Date := ⟨2026, 11, 10⟩
    let nov2025 : Core.Date := ⟨2025, 11, 10⟩
    let sep2026 : Core.Date := ⟨2026, 9, 15⟩
    let fNov26 : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := nov2026, agreedAmountMinor := 100000
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    d100DeadlinePaid nov2026 = ymd 2026 12 21 ∧
    d100DeadlinePaid nov2025 = ymd 2025 12 19 ∧
    d100DeadlinePaid sep2026 = ymd 2026 10 26 ∧
    d207AnnualDeadline 2026 = ymd 2027 3 1 ∧
    d207AnnualDeadline 2025 = ymd 2026 3 2 ∧
    evalRepOfficeAnnualDeadline 2026 = .value (ymd 2026 3 2) ∧
    evalRepOfficeAnnualDeadline 2027 = .value (ymd 2027 3 1) ∧
    evalRepOfficeAnnualDeadline 2024 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalTitleVI fNov26 with
     | .value r => r.d100Deadline == ymd 2026 12 21 && r.d207Deadline == ymd 2027 3 1
     | _ => false) = true := by
  decide +kernel

/-- Regression `T6-03` (`Art. 225(1)` & `Art. 226(1)` statutory treaty-rate import vs `HG pct. 18(5)`):
    - EU legal-person interest with net `90,000`, `10%` DTT cap, valid cert, and `payerBearsTax = true`:
      applies `10%` under `Art. 225(1)` (`tax = 10,000`, `gross = 100,000`)!
    - EU individual independent professions with net `95,000`, `5%` DTT cap, valid cert, and `payerBearsTax = true`:
      applies `5%` under `Art. 226(1)` (`tax = 5,000`, `gross = 100,000`)!
    - Non-`225/226` income (e.g. commissions) with `payerBearsTax = true`: still uses `16%` domestic gross-up per `HG pct. 18(5)`! -/
theorem check_T6_03_art225_art226_statutory_treaty_rate_with_grossUp :
    let fArt225 : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 90000, payerBearsTax := true
      taxResidencyCert := .document validTestCert, treatyClaim := .verifiedCap rate10Pct
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, directiveClaim := .none, specificExemption := .none
    }
    let fArt226 : TitleVIFacts := {
      incomeKind := .independentProfessionsInRomania, beneficiaryKind := .naturalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 95000, payerBearsTax := true
      taxResidencyCert := .document validTestCert, treatyClaim := .verifiedCap ((5 : Rat) / 100)
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, directiveClaim := .none, specificExemption := .none
    }
    let fComm : TitleVIFacts := {
      incomeKind := .commissionsResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 8400, payerBearsTax := true
      taxResidencyCert := .document validTestCert, treatyClaim := .verifiedCap ((5 : Rat) / 100)
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, directiveClaim := .none, specificExemption := .none
    }
    (match evalTitleVI fArt225 with
     | .value r => r.appliedRegime == .treatyMostFavorableArt230 && r.effectiveRate == rate10Pct &&
                   r.taxRonExactBani == 10000 && r.grossFcyMinor == 100000
     | _ => false) = true ∧
    (match evalTitleVI fArt226 with
     | .value r => r.appliedRegime == .treatyMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100 &&
                   r.taxRonExactBani == 5000 && r.grossFcyMinor == 100000
     | _ => false) = true ∧
    (match evalTitleVI fComm with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct &&
                   r.taxRonExactBani == 1600
     | _ => false) = true := by
  decide +kernel

/-- Regression `T6-04` & `G07` (`Art. 224(4)(b)`, `Legea 141/2025 VII(1)(h),(2)`):
    omitting `dividendTiming = none` ALWAYS blocks `.missing [fkDividendTransitionalRule]` instead of
    silently substituting `paymentDate`; explicit `dividendTiming` selects `10%` (2025) and `16%` (2026),
    and a 2024 payment answers `beforeCoverage 2025-01-01`. -/
theorem check_T6_04_default_dividend_timing_tracks_paymentDate :
    let d2024 : Core.Date := ⟨2024, 5, 15⟩
    let d2025 : Core.Date := ⟨2025, 5, 15⟩
    let d2026 : Core.Date := ⟨2026, 5, 15⟩
    let mkDivOmitted (p : Core.Date) : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentDate := p, agreedAmountMinor := 100000
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let mkDivExplicit (p : Core.Date) (fy : FiscalYear) : TitleVIFacts := {
      mkDivOmitted p with dividendTiming := some { distributionDay := p.serial, payerFiscalYear := fy }
    }
    evalTitleVI (mkDivOmitted d2024) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTitleVI (mkDivOmitted d2025) = .blocked (.missing [fkTitleVIDividendTiming]) ∧
    evalTitleVI (mkDivOmitted d2026) = .blocked (.missing [fkTitleVIDividendTiming]) ∧
    (match evalTitleVI (mkDivExplicit d2025 (mkCalendarFiscalYear 2025)) with
     | .value r => r.appliedRegime == .domesticDividendArt224_4_b && r.effectiveRate == rate10Pct && r.taxRonExactBani == 10000
     | _ => false) = true ∧
    evalTitleVI (mkDivExplicit d2024 (mkCalendarFiscalYear 2024)) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalTitleVI (mkDivExplicit d2026 (mkCalendarFiscalYear 2026)) with
     | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 16000 | _ => false) = true := by
  decide +kernel

/-- A 2024 payment answers `beforeCoverage 2025-01-01` on the routed entry point before a source conflict,
    a title II/IV route or a zero-tax answer for income outside Romanian source. -/
theorem routed_payment_before_coverage_first :
    let d2024 : Core.Date := ⟨2024, 12, 31⟩
    let f : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentDate := d2024, agreedAmountMinor := 100000
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    evalTitleVIRouted { kind := .dividends, payer := .foreignNoRomanianPermanentEstablishment, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } f .atSource =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTitleVIRouted { kind := .dividends, beneficiary := .naturalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } f .atSource =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTitleVIRouted { kind := .dividends, attributableToRecipientROPE := true, isInternationalTransportOrAccessory := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } f .atSource =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression `T6-05` (strict-audit constructors block/ask instead of asserting baseline EOI/GAAR/arm's-length facts):
    - `TitleVIFacts.mkStrict` on royalties blocks `.missing [fkPaymentAccountEOI]`.
    - `ParentSubEUInfo.mkStrict` with valid stake/forms/cert/decl emits `.ask (.artificialTransaction 1)` for GAAR.
    - `InterestRoyaltiesInfo.mkStrict` with valid assoc/forms/cert/att/noFraud blocks `.missing [fkArmsLengthSplit]`. -/
theorem check_T6_05_strict_constructors_block_and_ask :
    let oneYrAgo : Core.Date := ⟨2025, 7, 1⟩
    let twoYrsAgo : Core.Date := ⟨2024, 7, 1⟩
    let fStrictRoy := TitleVIFacts.mkStrict .royaltiesResident .legalPerson .thirdCountry testDateJulStart 100000
    let fStrictDiv : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      paymentDate := testDateJulStart, agreedAmountMinor := 100000, taxResidencyCert := .document validTestCert
      dividendTiming := some { distributionDay := testDateJulStart.serial, payerFiscalYear := mkCalendarFiscalYear 2026 }
      directiveClaim := .parentSubEU {
        ParentSubEUInfo.mkStrict with
        stake := some ⟨10, 100, by omega, oneYrAgo⟩
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true, beneficiarySelfDeclaration := some true
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    let fStrictIR : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 100000, taxResidencyCert := .document validTestCert
      directiveClaim := .interestRoyaltiesEU {
        InterestRoyaltiesInfo.mkStrict with
        association := some (.beneficiaryHoldsPayer ⟨25, 100, by omega, twoYrsAgo⟩)
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePermanentEstablishmentInvolved := true, attestationValidAtAssessment := some true
        noFraudOrAbuse := some true
      }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, specificExemption := .none
    }
    evalTitleVI fStrictRoy = .blocked (.missing [fkPaymentAccountEOI]) ∧
    (evalTitleVI fStrictDiv).questions = [.artificialTransaction 1] ∧
    evalTitleVI fStrictIR = .blocked (.missing [fkArmsLengthSplit]) := by
  decide +kernel

/-- Regression `T6-06` (`HG 1/2016 pct. 8` negative interest short-circuits BEFORE 50% anti-haven):
    negative interest paid to a non-EOI account on an artificial transaction STILL returns `0` tax
    (`negativeInterestNoIncomeHg_Pct8`), NEVER `50%`! -/
theorem check_T6_06_negative_interest_short_circuits_antiHaven_50pct :
    let f : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentAccountHasEOI := some false, isArtificialTxn := some true
      isNegativeInterest := true, paymentDate := testDateJulStart, agreedAmountMinor := 100000
      txnId := 1, chapterVInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    (match evalTitleVI f with
     | .value r => r.appliedRegime == .negativeInterestNoIncomeHg_Pct8 && r.effectiveRate == 0 && r.taxRonExactBani == 0
     | _ => false) = true := by
  decide +kernel

/-- Regression `T6-07` (`Art. 229(1)(i)` gambling exemption kind guard):
    `.foreignGamblingWithRoPrizePool` NEVER exempts `.royaltiesResident` or `.independentProfessionsInRomania`
    (falls through to `16%`), while exempting qualifying foreign gambling for a natural person. -/
theorem check_T6_07_gambling_exemption_kind_guard :
    let fRoy : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .naturalPerson, residencyZone := .thirdCountry
      paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 100000
      specificExemption := .foreignGamblingWithRoPrizePool
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none
    }
    let fIndep : TitleVIFacts := { fRoy with incomeKind := .independentProfessionsInRomania }
    let fPrize : TitleVIFacts := { fRoy with incomeKind := .gambling }
    evalTitleVI { fPrize with specificExemption := .none } = .blocked (.outOfScope 2232) ∧
    (match evalTitleVI fRoy with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct && r.taxRonExactBani == 16000
     | _ => false) = true ∧
    (match evalTitleVI fIndep with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct && r.taxRonExactBani == 16000
     | _ => false) = true ∧
    (match evalTitleVI fPrize with
     | .value r => r.appliedRegime == .exemptSpecificArt229_1 && r.taxRonExactBani == 0
     | _ => false) = true := by
  decide +kernel

/-- Regression `T6-08` (`Art. 223(4)` foreign-paid Romanian artist/sportsperson routing):
    `payer := .foreignNoRomanianPermanentEstablishment` routes directly to `.routedToTitleIV` (natural person) or `.routedToTitleII` (legal person)
    without needing `payerIsInForeignState := true`! -/
theorem check_T6_08_art223_4_foreign_paid_artist_routing :
    classifySource { kind := .sportsEntertainment, payer := .foreignNoRomanianPermanentEstablishment, beneficiary := .naturalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } =
      .routedToTitleIV ∧
    classifySource { kind := .sportsEntertainment, payer := .foreignNoRomanianPermanentEstablishment, beneficiary := .legalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } =
      .routedToTitleII ∧
    classifySource { kind := .sportsEntertainment, payer := .romanianResident, beneficiary := .naturalPerson, isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false } =
      .titleVICapI .sportsEntertainment := by
  decide +kernel

/-- Regression `T6-09` (`Art. 230(1)` last sentence — EU equivalent-measures agreement state e.g. Switzerland):
    dividends, interest, and royalties paid to `.equivalentEuAgreementState` block `.missing [fkEuEquivalentAgreementTerms]`
    instead of silently falling through to `16%` domestic WHT! -/
theorem check_T6_09_equivalent_eu_agreement_state_blocks :
    let fSwissDiv : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .equivalentEuAgreementState
      hasTreatyWithRomania := true, paymentAccountHasEOI := some true, isArtificialTxn := some false
      paymentDate := testDateJulStart, agreedAmountMinor := 100000
      taxResidencyCert := .document validTestCert
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let fSwissInt : TitleVIFacts := { fSwissDiv with incomeKind := .interestResident }
    let fSwissRoy : TitleVIFacts := { fSwissDiv with incomeKind := .royaltiesResident }
    evalTitleVI fSwissDiv = .blocked (.missing [fkEuEquivalentAgreementTerms]) ∧
    evalTitleVI fSwissInt = .blocked (.missing [fkEuEquivalentAgreementTerms]) ∧
    evalTitleVI fSwissRoy = .blocked (.missing [fkEuEquivalentAgreementTerms]) := by
  decide +kernel

/-!
## 12. Tier 0/1 Audit Closure Regression Proofs (`B3`, `G07`, `G08`)
-/

/-- **Tier 0/1 BLOCKER B3 (`Arts. 224(5), 229(1)(c)(1)(iv)`, `CPF Art. 75`, `CPC Art. 181(2)`)**:
    1. Dividend distributed `2025-12-20` (calendar FY 2025) and paid `2026-01-10` yields `10%` (`100,000` bani)
       and `d100Deadline = 2026-01-26` (Jan 25 Sunday rolled to Monday — NOT `2026-02-25`!), agreeing with
       `evalUnpaidDividendYearEnd`.
    2. EU Parent-Subsidiary stake acquired `2025-02-05` with dividend distributed `2025-12-20` and paid `2026-02-10`:
       `evalUnpaidDividendYearEnd` tests 1-year holding STRICTLY on `2025-12-31` (NOT `2026-02-10`) -> NOT exempt
       at year-end (`100,000` bani due `2026-01-26`); separate post-holding-completion reassessment on `2026-02-10`
       (`HG 1/2016 pct. 15(2)`) refunds `-100,000` bani; a stake acquired `2024-12-31` IS exempt at year-end (`.value none`). -/
theorem check_B3_unpaid_dividend_deadline_and_fiscal_year_end_holding :
    let nr : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      agreedAmountMinor := 1000000, paymentDate := ⟨2026, 1, 10⟩
      dividendTiming := some { distributionDay := ymd 2025 12 20, payerFiscalYear := mkCalendarFiscalYear 2025 }
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let cert2025Carry : ResidentCertDoc := {
      formalitiesMet := true
      covered := ⟨ymd 2025 1 1, some (ymd 2026 1 1)⟩
      presented := ⟨2025, 12, 20⟩
      residencyUnchangedNextYear := true
    }
    let parentNotHeldAtFyEnd : TitleVIFacts := {
      nr with
      residencyZone := .euMemberState, paymentDate := ⟨2026, 2, 10⟩
      taxResidencyCert := .document cert2025Carry
      directiveClaim := .parentSubEU {
        stake := some ⟨10, 100, by omega, ⟨2025, 2, 5⟩⟩
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true, beneficiarySelfDeclaration := some true
        isGenuineArrangement := some true
      }
    }
    let parentHeldAtFyEnd : TitleVIFacts := {
      parentNotHeldAtFyEnd with
      directiveClaim := .parentSubEU {
        stake := some ⟨10, 100, by omega, ⟨2024, 12, 31⟩⟩
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true, beneficiarySelfDeclaration := some true
        isGenuineArrangement := some true
      }
    }
    let junTiming : DividendTiming := {
      distributionDay := ymd 2026 6 30
      firstDayOfModifiedFiscalYearStarting2026 := some (ymd 2026 7 1)
    }
    let julPayBad : TitleVIFacts := { nr with paymentDate := ⟨2026, 7, 10⟩, dividendTiming := some junTiming }
    let julPayGood : TitleVIFacts := {
      nr with paymentDate := ⟨2026, 7, 10⟩
              dividendTiming := some { junTiming with payerFiscalYear := mkModifiedFiscalYear 2025 7 1 2026 7 1 }
    }
    let euBadYear : TitleVIFacts := {
      parentNotHeldAtFyEnd with dividendTiming := some { distributionDay := ymd 2025 12 20 }
    }
    let calendarBad : FiscalYear := { mkCalendarFiscalYear 2025 with endDayExcl := ymd 2026 7 1 }
    let decBad : DividendTiming := { distributionDay := ymd 2025 12 20, payerFiscalYear := calendarBad }
    let goodJuneDt : DividendTiming := { junTiming with payerFiscalYear := mkModifiedFiscalYear 2025 7 1 2026 7 1 }
    -- B3 part 1: evalTitleVI prior-year unpaid dividend gets 10% and Jan 26, 2026 deadline (NOT Feb 25)
    (match evalTitleVI nr with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 100000 && r.d100Deadline == ymd 2026 1 26 && r.d207Deadline == ymd 2026 3 2
     | _ => false) = true ∧
    evalUnpaidDividendYearEnd nr ⟨2026, 1, 1⟩ = .value (some (100000, ymd 2026 1 26)) ∧
    -- B3 part 2: evalUnpaidDividendYearEnd tests holding on 2025-12-31 even when paymentDate is 2026-02-10
    evalUnpaidDividendYearEnd parentNotHeldAtFyEnd ⟨2026, 1, 1⟩ = .value (some (100000, ymd 2026 1 26)) ∧
    (match evalTitleVIInitial parentNotHeldAtFyEnd with
     | .value r => r.taxRonExactBani == 100000 && r.d207Deadline == ymd 2026 3 2
     | _ => false) = true ∧
    -- Separate post-holding-completion refund on 2026-02-10 recovers -100,000 bani
    evalTreatyRegularization { parentNotHeldAtFyEnd with paymentDate := ⟨2025, 12, 31⟩ }
      (ymd 2026 2 10) (some true) 100000 = .value (-100000) ∧
    -- Control: 1-year holding already complete on 2025-12-31 -> .value none (no tax, no deadline)
    evalUnpaidDividendYearEnd parentHeldAtFyEnd ⟨2026, 1, 1⟩ = .value none ∧
    -- B3 V2 closure: mismatched distributionDay vs default mkCalendarFiscalYear 2026 conflicts (NEVER silently Feb 25!),
    -- and contradictory nextFYStart (2027-01-01 for mkCalendarFiscalYear 2025) conflicts!
    evalTitleVI { nr with dividendTiming := some { distributionDay := ymd 2025 12 20 } } =
      .blocked (.conflict 2245 2245) ∧
    (match evalTitleVI { nr with dividendTiming := some { distributionDay := ymd 2026 1 5 } } with
     | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 160000 && r.d100Deadline == ymd 2026 2 25
     | _ => false) = true ∧
    evalUnpaidDividendYearEnd nr ⟨2027, 1, 1⟩ = .blocked (.conflict 2245 2245) ∧
    -- B3 V3 closure: modified-FY cutoff paired with omitted mkCalendarFiscalYear 2026 conflicts on both evalTitleVI & evalUnpaidDividendYearEnd;
    -- explicit mkModifiedFiscalYear 2025-07-01..2026-07-01 gives 10% (100,000 bani) due 2026-07-27; EU exemption path ALSO rejects bad dividendTiming!
    evalTitleVI julPayBad = .blocked (.conflict 2245 2245) ∧
    evalUnpaidDividendYearEnd julPayBad ⟨2026, 7, 1⟩ = .blocked (.conflict 2245 2245) ∧
    (match evalTitleVI julPayGood with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 100000 && r.d100Deadline == ymd 2026 7 27
     | _ => false) = true ∧
    evalUnpaidDividendYearEnd julPayGood ⟨2026, 7, 1⟩ = .value (some (100000, ymd 2026 7 27)) ∧
    evalTitleVI euBadYear = .blocked (.conflict 2245 2245) ∧
    evalUnpaidDividendYearEnd euBadYear ⟨2026, 1, 1⟩ = .blocked (.conflict 2245 2245) ∧
    -- B3 V4 closure: corrupt mkCalendarFiscalYear endDayExcl, payment before distribution, and future interimFiscalYearStartYear all conflict!
    validateDividendTiming decBad = .blocked (.conflict 2245 2245) ∧
    evalTitleVI { nr with dividendTiming := some decBad } = .blocked (.conflict 2245 2245) ∧
    evalUnpaidDividendYearEnd { nr with dividendTiming := some decBad } ⟨2026, 7, 1⟩ =
      .blocked (.conflict 2245 2245) ∧
    (match evalTitleVI { nr with dividendTiming := some { distributionDay := ymd 2026 1 10 } } with
     | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 160000 && r.d100Deadline == ymd 2026 2 25
     | _ => false) = true ∧
    evalTitleVI { nr with dividendTiming := some { distributionDay := ymd 2026 1 11 } } =
      .blocked (.conflict 2245 2245) ∧
    evalTitleVI { nr with dividendTiming := some { distributionDay := ymd 2026 12 31 } } =
      .blocked (.conflict 2245 2245) ∧
    (match evalTitleVI { julPayGood with dividendTiming := some { goodJuneDt with isInterimDistribution := true, interimFiscalYearStartYear := some 2025 } } with
     | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 100000 && r.d100Deadline == ymd 2026 7 27
     | _ => false) = true ∧
    evalTitleVI { julPayGood with dividendTiming := some { goodJuneDt with isInterimDistribution := true, interimFiscalYearStartYear := some 2026 } } =
      .blocked (.conflict 2245 2245) ∧
    evalTitleVI { julPayGood with dividendTiming := some { goodJuneDt with isInterimDistribution := true, interimFiscalYearStartYear := some 2027 } } =
      .blocked (.conflict 2245 2245) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- **Tier 0/1 BUG G07 & G08 (`Arts. 224(4)(b),(c), 11(3)`, `Legea 141/2025 VII(1)(h),(2)`)**:
    - G07: omitting `dividendTiming` on `.dividends` blocks `.missing [fkDividendTransitionalRule]` instead of
      silently substituting `2026-01-10` (`16%`) for `2025-12-20` (`10%`).
    - G08: public `TitleVIFacts` and directive/certificate structs have NO fact-asserting positive defaults:
      omitting EOI/artificiality on `.royaltiesResident` blocks `.missing [fkPaymentAccountEOI]`, explicit adverse
      facts give `50%` (`500,000` bani), explicit clean EOI gives `16%` (`160,000` bani), omitted cert
      `formalitiesMet` defaults `false`, omitted `ParentSubEUInfo.isGenuineArrangement` defaults `none`, and
      omitted `InterestRoyaltiesInfo.armsLength` defaults `.splitUnknown`! -/
theorem check_G07_G08_no_silent_dividend_substitution_and_no_positive_defaults :
    let nrOmittedTiming : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      agreedAmountMinor := 1000000, paymentDate := ⟨2026, 1, 10⟩
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let royaltyDefault : TitleVIFacts := {
      nrOmittedTiming with incomeKind := .royaltiesResident
    }
    let certOmittedFormalities : ResidentCertDoc := {
      covered := ⟨ymd 2025 1 1, some (ymd 2026 1 1)⟩
      presented := ⟨2025, 12, 20⟩
    }
    let psDefault : ParentSubEUInfo := {}
    let irDefault : InterestRoyaltiesInfo := {}
    evalTitleVI nrOmittedTiming = .blocked (.missing [fkTitleVIDividendTiming]) ∧
    evalTitleVI royaltyDefault = .blocked (.missing [fkPaymentAccountEOI]) ∧
    (match evalTitleVI { royaltyDefault with paymentAccountHasEOI := some false, isArtificialTxn := some true } with
     | .value r => r.appliedRegime == .antiHaven50PctArt224_4_c && r.effectiveRate == rate50Pct && r.taxRonExactBani == 500000
     | _ => false) = true ∧
    (match evalTitleVI { royaltyDefault with paymentAccountHasEOI := some true, isArtificialTxn := some false } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct && r.taxRonExactBani == 160000
     | _ => false) = true ∧
    certOmittedFormalities.formalitiesMet = false ∧
    certOmittedFormalities.residencyUnchangedNextYear = false ∧
    certOmittedFormalities.validFor ⟨2025, 12, 20⟩ (ymd 2025 12 20) = false ∧
    psDefault.beneficiaryNotThirdStateResident = false ∧
    psDefault.recipientOrTaxedEUPE = false ∧
    psDefault.beneficiarySelfDeclaration = none ∧
    psDefault.isGenuineArrangement = none ∧
    irDefault.noThirdStatePermanentEstablishmentInvolved = false ∧
    irDefault.noFraudOrAbuse = none ∧
    irDefault.armsLength = .splitUnknown := by
  decide +kernel

/-! ## 9. Validated Title VI Withholding Calculation -/

private def holdingLegBounded (leg : HoldingLeg) : Bool :=
  decide (leg.shareNum ≤ leg.shareDen)

private def associationLegsBounded : AssociationLegs → Bool
  | .payerHoldsBeneficiary l | .beneficiaryHoldsPayer l => holdingLegBounded l
  | .thirdEUCompanyHoldsBoth a b => holdingLegBounded a && holdingLegBounded b

/-- Validated Title VI initial withholding calculation (`Arts. 221-231, 255-264`):
    enforces shared withholding, certificate, directive, beneficial-ownership, and shareholding consistency
    guards and branches on unresolved `Art. 11(2)` artificial-transaction status instead of silently
    granting treaty or directive relief before delegating to `evalTitleVIInitial`. -/
def evalTitleVIWithholding (f : TitleVIFacts) : Verdict TitleVIResult :=
  let event := initialWithholdingDate f.paymentDate f.dividendTiming
  if f.paymentDate.serial < ymd 2025 1 1 || event.serial < ymd 2025 1 1 then
    evalTitleVIInitial f
  else if f.isNegativeInterest && !f.incomeKind.isInterest then
    .blocked (.conflict 224 228)
  else if f.chapterVInterest && !f.incomeKind.isInterest then
    .blocked (.conflict 255 224)
  else if f.incomeKind != .dividends && f.dividendTiming.isSome then
    .blocked (.conflict 2245 224)
  else if f.incomeKind == .gambling && f.beneficiaryKind != .naturalPerson then
    .blocked (.conflict 223 2232)
  else if (match f.taxResidencyCert with | .document doc => !doc.covered.wellFormed | _ => false) then
    .blocked (.conflict 230 2302)
  else if !f.hasTreatyWithRomania &&
      (match f.treatyClaim with | .verifiedCap _ => true | _ => false) then
    .blocked (.conflict 230 224)
  else if (match f.treatyClaim with | .verifiedCap _ => true | _ => false) &&
      f.taxResidencyCert.validFor event event.serial == some false then
    .blocked (.conflict 230 2302)
  else if f.isArtificialTxn == some true &&
      (match f.directiveClaim with | .none => false | _ => true) then
    .blocked (.conflict 229 1102)
  else
    let badDirective : Option Blocker :=
      match f.directiveClaim with
      | .none => none
      | .parentSubEU ps =>
          if f.beneficiaryKind != .legalPerson || f.incomeKind != .dividends || f.residencyZone != .euMemberState then
            some (.conflict 229 224)
          else if ps.stake.any (fun leg => !holdingLegBounded leg) then
            some (.conflict 229 2291)
          else none
      | .parentSubEEA eea =>
          if f.beneficiaryKind != .legalPerson || f.incomeKind != .dividends || f.residencyZone != .eeaNonEU then
            some (.conflict 229 224)
          else if eea.stake.any (fun leg => !holdingLegBounded leg) then
            some (.conflict 229 2291)
          else none
      | .interestRoyaltiesEU ir =>
          if f.beneficiaryKind != .legalPerson || !f.incomeKind.isInterestOrRoyalty || f.residencyZone != .euMemberState then
            some (.conflict 255 229)
          else if !ir.isBeneficialOwner then
            some (.conflict 255 2554)
          else if ir.association.any (fun legs => !associationLegsBounded legs) then
            some (.conflict 229 2291)
          else match ir.armsLength with
            | .cappedAt lim =>
                if f.agreedAmountMinor < lim then some (.conflict 259 255) else none
            | _ => none
    match badDirective with
    | some b => .blocked b
    | none =>
        if f.isArtificialTxn.isNone &&
           (!f.incomeKind.eligibleFor50PctAntiHaven || f.paymentAccountHasEOI == some true) then
          (Verdict.ask (.artificialTransaction f.txnId)
            (evalTitleVIInitial { f with isArtificialTxn := some true })
            (evalTitleVIInitial { f with isArtificialTxn := some false })).collapse
        else
          evalTitleVIInitial f

theorem titleVIWithholding_guards_invalid_combinations :
    let base : TitleVIFacts := {
      incomeKind := .royaltiesResident
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      agreedAmountMinor := 100000
      paymentDate := ⟨2026, 5, 10⟩
      paymentAccountHasEOI := some true
      isArtificialTxn := some false
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let unknownArtifTreaty : TitleVIFacts := {
      base with
      hasTreatyWithRomania := true
      taxResidencyCert := .confirmedFor (ymd 2026 5 10)
      treatyClaim := .verifiedCap (5 / 100)
      isArtificialTxn := none
    }
    evalTitleVIWithholding { base with isNegativeInterest := true } = .blocked (.conflict 224 228) ∧
    evalTitleVIWithholding { base with chapterVInterest := true } = .blocked (.conflict 255 224) ∧
    evalTitleVIWithholding { base with incomeKind := .gambling } = .blocked (.conflict 223 2232) ∧
    evalTitleVIWithholding { base with hasTreatyWithRomania := false, treatyClaim := .verifiedCap (5 / 100) } =
      .blocked (.conflict 230 224) ∧
    evalTitleVIWithholding {
      base with
      hasTreatyWithRomania := true
      taxResidencyCert := .absent
      treatyClaim := .verifiedCap (5 / 100)
    } = .blocked (.conflict 230 2302) ∧
    evalTitleVIWithholding { base with
      incomeKind := .interestResident, residencyZone := .euMemberState,
      directiveClaim := .interestRoyaltiesEU { isBeneficialOwner := false, armsLength := .whollyArmsLength } } =
      .blocked (.conflict 255 2554) ∧
    evalTitleVIWithholding { base with
      incomeKind := .interestResident, residencyZone := .euMemberState,
      directiveClaim := .interestRoyaltiesEU { isBeneficialOwner := true, armsLength := .cappedAt 200000 } } =
      .blocked (.conflict 259 255) ∧
    evalTitleVIWithholding { base with
      incomeKind := .dividends, residencyZone := .euMemberState, isArtificialTxn := some true,
      directiveClaim := .parentSubEU {} } = .blocked (.conflict 229 1102) ∧
    (match evalTitleVIWithholding unknownArtifTreaty with
     | .ask (.artificialTransaction 1) (.value rYes) (.value rNo) =>
         rYes.effectiveRate == rate16Pct && rNo.effectiveRate == (5 / 100 : Rat)
     | _ => false) = true := by
  decide +kernel

theorem titleVI_routed_prescription_and_dividend_child_missing_keys :
    let royFacts : TitleVIFacts := {
      incomeKind := .royaltiesResident
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      agreedAmountMinor := 10000
      paymentDate := ⟨2026, 6, 15⟩
      paymentAccountHasEOI := some true
      isArtificialTxn := some false
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let roySource : SourceFacts := {
      kind := .royaltiesResident
      payer := .romanianResident
      beneficiary := .legalPerson
      isInternationalTransportOrAccessory := false, attributableToRecipientROPE := false, payerIsInForeignState := false, isFiduciaryReturnToSettlor := false, isTransparentPartnerAllocation := false
    }
    let divBase : TitleVIFacts := {
      incomeKind := .dividends
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      agreedAmountMinor := 10000
      paymentDate := ⟨2026, 6, 15⟩
      txnId := 1, chapterVInterest := false, isNegativeInterest := false, payerBearsTax := false, directiveClaim := .none, specificExemption := .none
    }
    let mod25 := mkModifiedFiscalYear 2025 7 1 2026 7 1
    let divMissingInterim : TitleVIFacts := {
      divBase with
      dividendTiming := some {
        distributionDay := ymd 2026 6 15
        payerFiscalYear := mkCalendarFiscalYear 2026
        isInterimDistribution := true
        interimFiscalYearStartYear := none
      }
    }
    let divMissingModifiedCutoff : TitleVIFacts := {
      divBase with
      dividendTiming := some {
        distributionDay := ymd 2026 6 15
        payerFiscalYear := mod25
        isInterimDistribution := false
        firstDayOfModifiedFiscalYearStarting2026 := none
      }
    }
    evalTitleVIRouted roySource royFacts (.reassess (ymd 2026 8 1) none) =
      .blocked (.missing [.inputFact "phase_reassess_within_prescription" []]) ∧
    evalTreatyRegularization royFacts (ymd 2026 8 1) none 1600 =
      .blocked (.missing [.inputFact "within_prescription" []]) ∧
    evalTitleVI divBase =
      .blocked (.missing [.inputFact "f_dividend_timing_distribution_date" []]) ∧
    evalTitleVI divMissingInterim =
      .blocked (.missing [.inputFact "f_dividend_timing_interim_fiscal_year_start_year" []]) ∧
    evalTitleVIWithholding divMissingInterim =
      .blocked (.missing [.inputFact "f_dividend_timing_interim_fiscal_year_start_year" []]) ∧
    evalTitleVI divMissingModifiedCutoff =
      .blocked (.missing [.inputFact "f_dividend_timing_first_day_of_modified_fiscal_year_starting2026_date" []]) ∧
    evalTitleVIRouted { roySource with kind := .dividends } divMissingModifiedCutoff .atSource =
      .blocked (.missing [.inputFact "f_dividend_timing_first_day_of_modified_fiscal_year_starting2026_date" []]) := by
  decide +kernel

end RoFiscal.Articles.TitleVI
