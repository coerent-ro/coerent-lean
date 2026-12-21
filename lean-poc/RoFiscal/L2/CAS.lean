-- ABOUTME: Thin forwarding module delegating Level 2 CAS threshold helpers and proofs to Art135_150_Cas_Gold.
-- ABOUTME: Retained temporarily while downstream callers migrate off the early L2/CAS module.

import RoFiscal.L2.Art135_150_Cas_Gold

namespace RoFiscal.L2.CAS

open RoFiscal.Core
open RoFiscal.L2.Art135_150_Cas_Gold

abbrev minBase : Bani → Bani → Bani := Art135_150_Cas_Gold.minBase
abbrev PermittedMinBase : Bani → Bani → Bani → Prop := Art135_150_Cas_Gold.PermittedMinBase
abbrev casRate : Rate := Art135_150_Cas_Gold.art135StandardCasRate
abbrev minDueExact : Bani → Bani → Rat := Art135_150_Cas_Gold.minDueExact
abbrev minDueBani : Bani → Bani → Bani := Art135_150_Cas_Gold.minDueBani

theorem minBase_spec (mw x b : Bani) (hmw : 0 < mw) :
    PermittedMinBase mw x b ↔ b = minBase mw x :=
  Art135_150_Cas_Gold.minBase_spec mw x b hmw

theorem minDueBani_exact (mw x : Bani) :
    minDueBani mw x * 4 = minBase mw x :=
  Art135_150_Cas_Gold.minDueBani_exact mw x

theorem cliff12 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (12 * mw) - minDueBani mw (12 * mw - 1) = 3 * mw :=
  Art135_150_Cas_Gold.cliff12 mw hmw

theorem cliff24 (mw : Bani) (hmw : 0 < mw) :
    minDueBani mw (24 * mw) - minDueBani mw (24 * mw - 1) = 3 * mw :=
  Art135_150_Cas_Gold.cliff24 mw hmw

theorem net_of_cas_drops_at_12 (mw : Bani) (hmw : 0 < mw) :
    12 * mw - minDueBani mw (12 * mw) < (12 * mw - 1) - minDueBani mw (12 * mw - 1) :=
  Art135_150_Cas_Gold.net_of_cas_drops_at_12 mw hmw

theorem net_of_cas_drops_at_24 (mw : Bani) (hmw : 0 < mw) :
    24 * mw - minDueBani mw (24 * mw) < (24 * mw - 1) - minDueBani mw (24 * mw - 1) :=
  Art135_150_Cas_Gold.net_of_cas_drops_at_24 mw hmw

end RoFiscal.L2.CAS
