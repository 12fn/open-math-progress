import W6
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem tall (g : Setup Y Z N) (hi : i ∈ selected n N)
    (ht : T ⊆ reds (Sift.residual n i)) :
    (3.98 * T.card - 5.7) * Real.log N < height T := by
  let f := fun p : ℕ => if p ∈ pool N (N^4) then
    price N ((↑(N^4:ℕ):ℝ)/p) * seen n i p else 0
  have h (p : ℕ) (hp : p ∈ T) : 3.98*Real.log N-Real.log p ≤ f p := by
    obtain ⟨hd,hm⟩ := mem_filter.mp (ht hp)
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hd
    have hn : N < p := lt_of_not_ge fun hn =>
      (clean_spec.mp (mem_filter.mp hi).1).2 _ (mem_primes.mpr ⟨hpr,hm,hn⟩) hdiv
    have h₀ := g.large.pos
    have h₁ := hpr.pos
    unfold f
    split
    · rw [seen,if_pos hdiv,mul_one,price, Nat.cast_pow,
        Real.log_div (by positivity) (by positivity),Real.log_pow, Nat.cast_ofNat]
      apply le_max_of_le_right
      linarith
    · rename_i h'
      have h₃ : N^4 < p := lt_of_not_ge fun hu => h' (mem_pool.mpr ⟨hpr,hm,hu,hn⟩)
      have hh := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)^4)
        (by exact_mod_cast h₃.le : _ ≤ (p:ℝ))
      rw [Real.log_pow,Nat.cast_ofNat] at hh
      linarith [g.log]
  have ht' : ∑ p ∈ T, f p ≤ penalty n N i := by
    rw [penalty]
    have h₀ : ∑ p ∈ T, f p = ∑ p ∈ T ∩ pool N (N^4),
        price N ((↑(N^4:ℕ):ℝ)/p) * seen n i p := by rw [← filter_mem_eq_inter,sum_filter]
    rw [h₀]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ =>
      mul_nonneg (le_max_left ..) (seen_nn ..))
  have h₄ := (sum_le_sum h).trans_lt (ht'.trans_lt (mem_filter.mp hi).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h₄
  unfold height
  linarith

theorem few (g : Setup Y Z N) (hi : i ∈ selected n N)
    (hn : Real.log (8*(n:ℝ)+1) ≤ 18.1*Real.log N) :
    (reds (Sift.residual n i)).card ≤ 5 := by
  let R := Sift.residual n i
  have hr : 0 < R := by unfold R Sift.residual;omega
  have hu : (R:ℝ) ≤ 8*(n:ℝ)+1 := by exact_mod_cast RedLog.residual_le n i
  have he := (tall g hi (Subset.refl _)).trans_le ((reds_log hr).trans
    ((Real.log_le_log (by exact_mod_cast hr) hu).trans hn))
  have hc := lt_of_mul_lt_mul_right he g.log.le
  by_contra! hf
  have hh : (6:ℝ) ≤ (reds R).card := by exact_mod_cast hf
  linarith

end
end A262954.Weights
