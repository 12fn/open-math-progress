import W2
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem tally_anti (L : LocalWeights) (h : m ≤ N) (a k H : ℕ) :
    tally L N a k H ≤ tally L m a k H := by
  refine sum_le_sum fun i _ => ?_
  unfold value
  rw [← prod_sdiff (primes_mono h)]
  have hn {p M : ℕ} (hp : p ∈ primes M) : (a + k*i)%p < p :=
    Nat.mod_lt _ (mem_primes.mp hp).1.pos
  apply mul_le_of_le_one_left
  · exact prod_nonneg fun p hp => sub_nonneg.mpr (L.le p (self_prime hp) _ (hn hp))
  refine prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · exact sub_nonneg.mpr (L.le p (self_prime (mem_sdiff.mp hp).1) _ (hn (mem_sdiff.mp hp).1))
  · exact sub_le_self _ (L.nn p (self_prime (mem_sdiff.mp hp).1) _ (hn (mem_sdiff.mp hp).1))

theorem density_ratio (L : LocalWeights) (g₀ : Ready Y m) (h : m ≤ N) :
    Real.log (m+1:ℕ) * density L m ≤ 1.001 * Real.log N * density L N := by
  have hv : Linear.norm L N ≤ Linear.norm L m := by
    unfold Linear.norm
    rw [← prod_sdiff (primes_mono h)]
    exact mul_le_of_le_one_left (norm_pos L m).le (prod_le_one
      (fun p hp => (adjust_pos L (mem_sdiff.mp hp).1).le)
      (fun p hp => adjust_le L (mem_sdiff.mp hp).1))
  have hc := coeff_pos (show 0 < Real.log Y by linarith [log_huge g₀.large])
  have h₁ := scale_lo g₀.base g₀.large g₀.above
  have h₂ := scale_hi g₀.base g₀.large (g₀.above.trans h)
  apply (mul_le_mul_of_nonneg_right h₁ (density_pos L m).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (density_pos L N).le)
  rw [density_eq,density_eq]
  have h₃ : (0:ℝ) < Linear.norm L N := norm_pos L N
  have h₄ := norm_pos L m
  have h₅ := B_pos m
  have h₆ := B_pos N
  field_simp
  exact hv

end
end A262954.Weights
