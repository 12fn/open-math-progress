import RSafe
import RFull
import HighValid

namespace HeightSwitch.Rapid.Fast
open OMA.S_oeis_a259899
attribute [local instance] High.config High.quality

theorem certified_10000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^10000) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n+shiftQ (K^2)) - 1⌋ := by
  have he : 3*(10^200)^50+7 < cut 19295 :=
    lt_trans (by decide +kernel : 3*(10^200)^50+7 < 4*(10^200)^50) far
  rw [← pow_mul] at he
  exact certify High.valid 19295 pass19295 hk hm he n hn hu

theorem h2_through_10000 :
    ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
      ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 10^10000 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  intro K hk hm
  refine ⟨shiftQ (K^2), -1,fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using certified_10000 hk hm n hn hu

end HeightSwitch.Rapid.Fast
#print axioms HeightSwitch.Rapid.Fast.h2_through_10000
