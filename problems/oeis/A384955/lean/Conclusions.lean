import Certified
import Valuation

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem named_fixed {n : ℕ} (h : n = 1 ∨ n = 1512) : a n = n := by
  rcases h with rfl | rfl <;> decide +kernel

theorem fixed_no_internal_zeros (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512 := by
  refine ⟨fun hn => fixed_below_45 ?_ hn, named_fixed⟩
  simpa [trailing_digits m t hm] using dense_sum_lt m t hm hz hn

theorem fixed_odd_without_four_eight (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512 := by
  refine ⟨fun hn => fixed_below_45 ?_ hn, named_fixed⟩
  simpa [trailing_digits m t hm] using odd_sum_lt m t hm hodd h₄ h₈ hn

end OMA.DecimalMultinomial

#print axioms OMA.DecimalMultinomial.fixed_no_internal_zeros
#print axioms OMA.DecimalMultinomial.fixed_odd_without_four_eight
