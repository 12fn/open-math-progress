import Concrete
import Scan
namespace HeightSwitch.Extend.Big
open OMA.S_oeis_a259899

attribute [local instance] config quality

set_option maxRecDepth 120000 in
set_option maxHeartbeats 20000000 in
lemma covered : 3*10^1000+7 < (limit 1920)^2 := by decide +kernel

theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^1000) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n+shiftQ (K^2)) - 1⌋ :=
  certify valid 1920 hk hm covered n hn hu

theorem h2_through_1000 :
    ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
      ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  intro K hk hm
  refine ⟨shiftQ (K^2), -1,fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using certified_1000 hk hm n hn hu
end HeightSwitch.Extend.Big
#print axioms HeightSwitch.Extend.Big.h2_through_1000
