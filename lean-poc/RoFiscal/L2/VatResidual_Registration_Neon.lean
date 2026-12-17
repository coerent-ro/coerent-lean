-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.L2.VatResidual_Gold

namespace RoFiscal.L2.VatResidual_Registration_Neon

open RoFiscal.Core RoFiscal.L2.VatResidual_Gold

def neonRegistrationEffective
    (hasEx validForHost : Bool)
    (start : Option Day)
    (supply : Day)
    (ceased : Option Bool) : Bool :=
  match hasEx, validForHost, start, ceased with
  | false, _, _, _ => false                        -- no "EX" identification code assigned (alin. (6))
  | true, false, _, _ => false                     -- "EX" code not notified/confirmed for this host MS (alin. (3) lit. b), (8), (10), (17))
  | true, true, none, _ => false                   -- effective date unverified; no deemed approval after 35 working days (alin. (10)-(12))
  | true, true, some _, none => false              -- cessation status as of supply unverified (alin. (8), (17))
  | true, true, some _, some true => false         -- status ceased as of supply (alin. (8), (17))
  | true, true, some effectiveFrom, some false =>  -- effective from communication/confirmation date onward (alin. (10))
      decide (effectiveFrom ≤ supply)

theorem registration_agrees (ex host : Bool) (start : Option Day) (supply : Day) (ceased : Option Bool) :
    smeRegistrationEffective ex host start supply ceased =
      neonRegistrationEffective ex host start supply ceased := by
  cases ceased with
  | none => cases ex <;> cases host <;> cases start <;> simp [smeRegistrationEffective, neonRegistrationEffective]
  | some stop =>
    cases ex <;> cases host <;> cases start <;> cases stop <;>
      simp [smeRegistrationEffective, neonRegistrationEffective]

end RoFiscal.L2.VatResidual_Registration_Neon
