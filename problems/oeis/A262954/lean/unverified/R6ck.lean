import R6cj
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked67108865 : checkBits 22 16777217 67108865 (total 22 91 11585 8193 2897) := by
  unfold checkBits
  decide +kernel

theorem million67 (hn : 0 < n) (hl : n ≤ 2^26) : GoalAt n := by
  rcases le_or_gt n (2^24) with h|h
  · exact million16 hn h
  exact certified (by decide) (by decide) checked67108865 h (by omega)

end Pack



end A262954
