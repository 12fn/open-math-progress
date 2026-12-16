import OMAStatements.S_oeis_a245626

namespace OMA.DecimalRace
open S_oeis_a245626
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem small_race {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ 10) : race 3 1 n ≤ race 1 3 n := by
  interval_cases n <;> decide +kernel
end OMA.DecimalRace
