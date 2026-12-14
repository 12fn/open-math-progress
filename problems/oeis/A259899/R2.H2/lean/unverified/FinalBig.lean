import Upper
import RunFast
namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality

theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^1000) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n+shiftQ (K^2)) - 1⌋ :=
  certify Big.valid 1921 hk hm (lt_trans (by decide +kernel : 3*10^1000+7 < 4*10^1000) covered) n hn hu

theorem h2_through_1000 :
    ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
      ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  intro K hk hm
  refine ⟨shiftQ (K^2), -1,fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using certified_1000 hk hm n hn hu
end HeightSwitch.Extend.Fast
#print axioms HeightSwitch.Extend.Fast.h2_through_1000
