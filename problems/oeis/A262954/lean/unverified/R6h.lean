import R6g
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem checked16777217 : checkBits 20 1000001 16777217 (total 20 64 5793 4097 1448) := by
  unfold checkBits
  decide +kernel

theorem million16 (hn : 0 < n) (hl : n ≤ 2^24) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  exact certified (by decide) (by decide) checked16777217 h (by omega)

end Pack


end A262954
