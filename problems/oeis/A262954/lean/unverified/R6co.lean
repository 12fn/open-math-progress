import R6cn
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked40000001 : checkBits 20 25000001 40000001 (reduced 20 40000001 61 7800 4801 1697) := by
  unfold checkBits
  decide +kernel

theorem million40 (hn : 0 < n) (hl : n ≤ 40000000) : GoalAt n := by
  rcases le_or_gt n 25000000 with h|h
  · exact million25 hn h
  exact cert_mod (by decide) (by decide) checked40000001 h (by omega)

end Pack


end A262954
