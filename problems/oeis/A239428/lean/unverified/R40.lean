import Bundle2
namespace A239428.Collision
open A239428.Sift
open Finset

noncomputable def weight (K Y d : ℕ) : ℝ :=
  ∏ p ∈ primes K Y ∩ d.primeFactors, (1+(K:ℝ)/p)

theorem positive (K Y d : ℕ) : 0 < weight K Y d :=
  prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos (by positivity)

theorem expand (K Y d : ℕ) :
    weight K Y d ≤ ∑ D ∈ (primes K Y).powerset,
      if modulus D ∣ d then ∏ p ∈ D, (K:ℝ)/p else 0 := by
  unfold weight
  rw [prod_one_add]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr (inter_subset_left (s₁ := primes K Y) (s₂ := d.primeFactors))) ?_)
  · refine sum_le_sum fun D h => ?_
    have hh := (mem_powerset.mp h).trans inter_subset_right
    have hd : modulus D ∣ d := dvd_trans (prod_dvd_prod_of_subset _ _ id hh)
      (Nat.prod_primeFactors_dvd d)
    rw [if_pos hd]
  · intro D _ _
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl

theorem component {K Y n : ℕ} {D : Finset ℕ} (h : D ⊆ primes K Y) :
    (∑ j ∈ range n, if modulus D ∣ j+1 then ∏ p ∈ D, (K:ℝ)/p else 0) ≤
      n * ∏ p ∈ D, (K:ℝ)/p^2 := by
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  have hm := modulus_pos (U := D) fun p hp => (prime_info.mp (h hp)).1
  have hd : ((n / modulus D:ℕ):ℝ) * modulus D ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (modulus D)
  have he : (∏ p ∈ D, (K:ℝ)/p) = modulus D * ∏ p ∈ D, (K:ℝ)/p^2 := by
    rw [modulus,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have := (prime_info.mp (h hp)).1.pos
    field_simp
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => by positivity)
end A239428.Collision
