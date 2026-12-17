-- ABOUTME: Checks Gemini 4 Neon's independent lease registration rule against Article 83(5) Gold.
-- ABOUTME: Covers ownership, statutory exclusions, and all dates including out-of-calendar verdicts.

import RoFiscal.L2.PitSscResidual_Gold

namespace RoFiscal.L2.PitSscResidual_Lease_Neon

open RoFiscal.Core RoFiscal.L3.CPFBridge RoFiscal.L2.PitSscResidual_Gold

def neonLeaseRegistration (kind : LeaseKind) (landlord : RegistrationRole) (eventDay : Day) :
    Verdict RegistrationOutcome :=
  match kind with
  | LeaseKind.agriculturalLease =>
    Verdict.value RegistrationOutcome.exempt
  | LeaseKind.ownerShortTermRooms =>
    Verdict.value RegistrationOutcome.exempt
  | LeaseKind.ordinary =>
    -- Fiscal Code Art. 83(5), CPF Art. 75, CPC Art. 181(1) pct. 2 & (2):
    -- 30 clear days exclude both eventDay (dies a quo) and the expiry day (dies ad quem),
    -- so the raw last day is eventDay + 31, rolled forward if non-working.
    let clearDaysExpiry : Day := eventDay + 31
    match landlord with
    | RegistrationRole.soleHolder =>
      Core.Verdict.map RegistrationOutcome.mustRegister (nextWorkingDayVerdict clearDaysExpiry)
    | RegistrationRole.designatedHolder =>
      Core.Verdict.map RegistrationOutcome.mustRegister (nextWorkingDayVerdict clearDaysExpiry)
    | RegistrationRole.otherCoHolder =>
      Verdict.value RegistrationOutcome.otherHolderFiles
    | RegistrationRole.notDesignatedYet =>
      Core.Verdict.map RegistrationOutcome.designateHolder (nextWorkingDayVerdict clearDaysExpiry)

theorem registration_agrees (kind : LeaseKind) (landlord : RegistrationRole) (eventDay : Day) :
    evalLeaseRegistration kind landlord eventDay = neonLeaseRegistration kind landlord eventDay := by
  cases kind <;> cases landlord <;> rfl

end RoFiscal.L2.PitSscResidual_Lease_Neon
