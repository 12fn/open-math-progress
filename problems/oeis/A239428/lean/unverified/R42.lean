import R41
namespace A239428.Collision
open A239428.Sift
open Finset
open Real (log)

theorem log_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ 2*log (1+x) := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+x by positivity)
  rw [mul_sub,mul_inv_cancel₀ (by positivity : 1+x ≠ 0)] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by linarith : 1 ≤ 1+x))]

theorem individual {K Y d s : ℕ} (h : weight K Y d ≤ (2:ℝ)^(16*s)) :
    (K:ℝ)*(∑ p ∈ primes K Y ∩ d.primeFactors, 4/(p:ℝ)) ≤ 128*s := by
  have hl := Real.log_le_log (positive K Y d) h
  rw [weight,Real.log_prod (fun _ _ => by positivity),Real.log_pow,Nat.cast_mul,
    Nat.cast_ofNat] at hl
  calc
    _ ≤ 8*∑ p ∈ primes K Y ∩ d.primeFactors, log (1+(K:ℝ)/p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨h₀,h₁,_⟩ := prime_info.mp (mem_inter.mp hp).1
      have hh : (K:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast h₀.pos : (0:ℝ)<p)).mpr
        (by exact_mod_cast h₁.le)
      have hv := log_lower (by positivity) hh
      rw [← mul_div_assoc,mul_comm (K:ℝ),mul_div_assoc]
      linarith only [hv]
    _ ≤ _ := by
      linarith only [hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (Nat.cast_nonneg (α := ℝ) s), Nat.cast_nonneg (α := ℝ) s]

theorem union_bound {ι : Type*} (T : Finset ι) (A : ι → Finset ℕ) (D : Finset ℕ)
    (h : D ⊆ T.biUnion A) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ D, f p) ≤ ∑ x ∈ T, ∑ p ∈ A x, f p := by
  calc
    _ ≤ ∑ p ∈ D, ∑ x ∈ T, if p ∈ A x then f p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨x,hx,hp⟩ := mem_biUnion.mp (h hp)
      simpa only [if_pos hp] using (single_le_sum (f := fun x => if p ∈ A x then f p else 0)
        (fun x _ => by split; exact hf _; exact le_rfl) hx)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => hf _)
end A239428.Collision
