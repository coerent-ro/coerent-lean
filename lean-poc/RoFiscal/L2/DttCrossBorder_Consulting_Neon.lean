-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.L2.DttCrossBorder_Gold

namespace RoFiscal.L2.DttCrossBorder_Consulting_Neon

open RoFiscal.Core RoFiscal.L2.DttCrossBorder_Gold

def neonBusinessProfitsExemption (pe : ConsultingPe) (certificate : Bool) (treatment : ConsultingTreatment) (antiAbusePassed : Bool) : Bool :=
  let peAllowsExclusiveResidence : Bool :=
    match pe with
    | ConsultingPe.none => true
    | ConsultingPe.notAttributable => true
    | ConsultingPe.attributable => false
    | ConsultingPe.unknown => false
  let treatmentAllowsExclusiveResidence : Bool :=
    match treatment with
    | ConsultingTreatment.exclusiveResidence => true
    | ConsultingTreatment.noBenefit => false
    | ConsultingTreatment.otherArticle => false
    | ConsultingTreatment.unknown => false
  peAllowsExclusiveResidence && certificate && treatmentAllowsExclusiveResidence && antiAbusePassed

theorem exemption_agrees (pe : ConsultingPe) (cert : Bool) (t : ConsultingTreatment) (passed : Bool) :
    businessProfitsExemption pe cert t passed = neonBusinessProfitsExemption pe cert t passed := by
  cases pe <;> cases cert <;> cases t <;> cases passed <;> rfl

end RoFiscal.L2.DttCrossBorder_Consulting_Neon
