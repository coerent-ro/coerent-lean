-- ABOUTME: Thin forwarding module delegating Level 2 CASS helpers and proofs to Art153_183_Cass_Gold.
-- ABOUTME: Retained temporarily while downstream callers migrate off the early L2/CASS module.

import RoFiscal.L2.Art153_183_Cass_Gold

namespace RoFiscal.L2.CASS

open RoFiscal.Core
open RoFiscal.L2.Art153_183_Cass_Gold

export RoFiscal.L2.Art153_183_Cass_Gold (bandBase)

abbrev cassRate : Rate := Art153_183_Cass_Gold.cassRate
abbrev pfaBase : Bani → Bani → Bool → Bani := Art153_183_Cass_Gold.pfaBase
abbrev pfaBaseForYear : Nat → Nat → Bani → Bool → Bani := Art153_183_Cass_Gold.pfaBaseForYear
abbrev PermittedBand : Bani → Bani → Bani → Prop := Art153_183_Cass_Gold.PermittedBand
abbrev annualChargeLei : Bani → Bani → Rat := Art153_183_Cass_Gold.annualChargeLei
abbrev annualChargeBani : Bani → Bani → Rat := Art153_183_Cass_Gold.annualChargeBani
abbrev D212Input := Art153_183_Cass_Gold.D212Input
abbrev groupCHAggregate : D212Input → Bani := Art153_183_Cass_Gold.groupCHAggregate
abbrev groupCHSettlementLei : D212Input → Rat := Art153_183_Cass_Gold.groupCHSettlementLei

theorem pfa_exempt_lipschitz (mw x : Bani) (hmw : 0 < mw) (hx : 0 ≤ x) :
    0 ≤ pfaBase mw (x + 1) true - pfaBase mw x true ∧
    pfaBase mw (x + 1) true - pfaBase mw x true ≤ 1 :=
  Art153_183_Cass_Gold.pfa_exempt_lipschitz mw x hmw hx

theorem pfa_cliff_at_zero (mw : Bani) (hmw : 0 < mw) :
    pfaBase mw 1 false - pfaBase mw 0 false = 6 * mw :=
  Art153_183_Cass_Gold.pfa_cliff_at_zero mw hmw

theorem pfa_capped_at_72_mw (mw x : Bani) (hmw : 0 < mw) (fe : Bool) :
    pfaBase mw x fe ≤ 72 * mw :=
  Art153_183_Cass_Gold.pfa_capped_at_72_mw mw x hmw fe

theorem pfaBaseForYear_2026_eq_pfaBase (mw : Nat) (x : Bani) (fe : Bool) :
    pfaBaseForYear 2026 mw x fe = pfaBase (mw : Int) x fe :=
  Art153_183_Cass_Gold.pfaBaseForYear_2026_eq_pfaBase mw x fe

theorem pfaBaseForYear_2025_vs_2026_cap :
    pfaBaseForYear 2025 405000 30000000 false = 24300000 ∧
    pfaBaseForYear 2026 405000 30000000 false = 29160000 :=
  Art153_183_Cass_Gold.pfaBaseForYear_2025_vs_2026_cap

theorem band_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedBand mw x b ↔ b = bandBase mw x :=
  Art153_183_Cass_Gold.band_spec mw x b hmw

theorem band_monotone (mw x y : Bani) (hmw : 0 < mw) (hxy : x ≤ y) :
    bandBase mw x ≤ bandBase mw y :=
  Art153_183_Cass_Gold.band_monotone mw x y hmw hxy

theorem inv_cliffs_6_12_24 (mw : Bani) (hmw : 0 < mw) :
    (bandBase mw (6 * mw - 1) = 0 ∧ bandBase mw (6 * mw) = 6 * mw) ∧
    (bandBase mw (12 * mw - 1) = 6 * mw ∧ bandBase mw (12 * mw) = 12 * mw) ∧
    (bandBase mw (24 * mw - 1) = 12 * mw ∧ bandBase mw (24 * mw) = 24 * mw) :=
  Art153_183_Cass_Gold.inv_cliffs_6_12_24 mw hmw

theorem net_drops_at_six_exact :
    let w : Bani := 405000
    annualChargeLei w (6 * w - 1) = 0 ∧
    annualChargeLei w (6 * w) = 2430 ∧
    (((6 * w : Rat) / 100 - annualChargeLei w (6 * w)) -
     (((6 * w - 1 : Bani) : Rat) / 100 - annualChargeLei w (6 * w - 1))) = -((242999 : Rat) / 100) :=
  Art153_183_Cass_Gold.net_drops_at_six_exact

theorem anaf_ex3_group_b :
    let ex3 : D212Input :=
      { januaryMW := 405000
        pfaNetBani := 6800000
        ipNetBani := 5000000
        dividendsNetPaidBani := 4800000
        otherCHBani := 0
        cassAlreadyWithheldLei := 4860 }
    groupCHAggregate ex3 = 9800000 ∧
    bandBase ex3.januaryMW (groupCHAggregate ex3) = 9720000 ∧
    annualChargeLei ex3.januaryMW (groupCHAggregate ex3) = 9720 ∧
    groupCHSettlementLei ex3 = 4860 :=
  Art153_183_Cass_Gold.anaf_ex3_group_b

end RoFiscal.L2.CASS
