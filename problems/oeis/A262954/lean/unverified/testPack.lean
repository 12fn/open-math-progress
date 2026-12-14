import R6cj
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked33554433 : checkBits 21 16777217 33554433 (total 21 77 8192 5793 2048) := by
  unfold checkBits
  decide +kernel

theorem million33 (hn : 0 < n) (hl : n ≤ 2^25) : GoalAt n := by
  rcases le_or_gt n (2^24) with h|h
  · exact million16 hn h
  exact certified (by decide) (by decide) checked33554433 h (by omega)

end Pack





