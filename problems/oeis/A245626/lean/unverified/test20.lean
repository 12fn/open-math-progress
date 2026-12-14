import certificate

namespace OMA.DecimalRace
open S_oeis_a245626
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem computed_at_twenty :
    computed (2^20+1) 7 20 1 = 29073 ∧ computed (2^20+1) 7 20 (-1) = 26527 := by
  decide +kernel
#print axioms computed_at_twenty
end OMA.DecimalRace
