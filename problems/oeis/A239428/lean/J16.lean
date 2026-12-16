import J15
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

variable {δ B : ℝ}

theorem short_any (hb : 0 ≤ b) (hu : β n b ≤ B) (hd : δ ≤ 1)
    (hh : (2:ℝ)^i ≤ δ*n) :
    rise (base b) n i*log n^4 ≤ B^2*δ*n/2 := by
  have h₁ : 2^i ≤ n := by
    exact_mod_cast hh.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hd)
  have ht : 0 ≤ β n b := mul_nonneg hb (sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (by positivity : 0 ≤ (2:ℝ)^i)
  unfold β at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hh (sq_nonneg B),
    mul_le_mul_of_nonneg_right (base_short hb (h₁.trans (Nat.le_succ _))) (by positivity : 0 ≤ log n^4),
    mul_nonneg (sq_nonneg b) (by positivity : 0 ≤ log n^4)]

theorem negligible (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*log n^4 ≤ δ*n := by
  have ht := (Short.log_power 4).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with n h hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<n)] at h
  exact h.le

theorem concentrate (hd : 0 < δ) (hu : δ ≤ 1) (B : ℝ) {k : ℕ} (hk : 1 ≤ δ*2^k) :
    ∀ᶠ n in atTop, (2:ℝ)^(order n-k) ≤ δ*n ∧
      (a n ≤ 1 → ∀ b : ℝ, 0 ≤ b → β n b ≤ B →
        (1-(3+B^2/2)*δ)*n ≤ rise (corr b) n (order n-k)*log n^4) := by
  filter_upwards [macroscopic hd hu hk,negligible hd] with n h ht
  refine ⟨h.1,?_⟩
  intro ha b hb hb'
  have he := must_vary ha (order n-k)
  rw [← avg_C] at he
  have hv := he.trans (add_le_add (le_refl _) (variation_bound b n (order n-k)))
  linarith only [h.2,ht,short_any hb hb' hu h.1,
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ log n^4)]

end
end A239428.Center
