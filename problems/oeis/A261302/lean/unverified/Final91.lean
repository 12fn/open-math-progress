import Extension120
import Tail117
open OMA.S_oeis_a261302
namespace Investigation
theorem jump_chain_safe_91 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 91) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x := by
  apply jump_chain_safe_of_prefix_sharp s j x C 1534537126114113442447973454946948329686334800683193115284 hs hz hc
  · norm_num
  · calc
      192*(2^j)^2 ≤ 192*(2^91)^2 := by gcongr <;> omega
      _ ≤ 1534537126114113442447973454946948329686334800683193115284 := by norm_num
  · exact CertifiedExtension.verified_prefix

theorem main_iff_jumps_over_91 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      91 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x) := by
  rw [main_iff_jump_chains]
  constructor
  · intro h s j x C hs hz hc _
    exact h s j x C hs hz hc
  · intro h s j x C hs hz hc
    by_cases hj : j ≤ 91
    · exact jump_chain_safe_91 s j x C hs hz hc hj
    · exact h s j x C hs hz hc (by omega)
end Investigation
#print axioms Investigation.zero_lower_neighbor_composite
#print axioms Investigation.consecutive_jump_gcds_coprime
#print axioms Investigation.jump_chain_bad_seed_bound_sharp
#print axioms Investigation.jump_chain_safe_91
#print axioms Investigation.main_iff_jumps_over_91

#print axioms CertifiedExtension.verified_prefix
#print axioms Investigation.stronger_hypothetical_composite_family
