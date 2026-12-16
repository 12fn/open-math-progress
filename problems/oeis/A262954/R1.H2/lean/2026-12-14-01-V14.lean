import V13
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

theorem Scale.primeCost (h : Scale A t) (hl : A*t ≤ r) (hp : p ∈ sector A t) (n : ℕ) :
    3 * Real.log t * (t:ℝ)^3 * rate n p ≤
      (if p ∈ available n r then 12*Real.log t else 0) +
      (if p ∈ reds (8*n+1) then 2*Real.log p else 0) := by
  have h₀ := h.log
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp hp
  have h₅ := h.range hp
  have hv : (t:ℝ)^3 < p := by exact_mod_cast h₄
  have he : 3 * Real.log t * (t:ℝ)^3 * rate n p ≤ 6*Real.log t := by
    rw [rate,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast h₁.pos)]
    have ha : ((blocked n p).card:ℝ) ≤ 2 := by exact_mod_cast bad_roots h₁ h₂ n
    linarith only [mul_le_mul_of_nonneg_left ha
      (by positivity : (0:ℝ) ≤ 3 * Real.log t * (t:ℝ)^3),mul_le_mul_of_nonneg_left hv.le h₀.le]
  by_cases hd : p ∣ 8*n+1
  · rw [if_pos (show p ∈ reds (8*n+1) from
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h₁,hd,by omega⟩,h₂⟩)]
    split <;> linarith only [he,h₅.1,h₀]
  rw [if_neg (show p ∉ reds (8*n+1) from fun hh =>
    hd (Nat.mem_primeFactors.mp (mem_filter.mp hh).1).2.1),add_zero]
  rcases (blocked n p).eq_empty_or_nonempty with hem|hne
  · rw [rate,hem,card_empty,Nat.cast_zero,zero_div,mul_zero]
    split <;> linarith
  have hs : Simple n p := ⟨h₁,by omega,hd,hne⟩
  rw [if_pos (show p ∈ available n r from mem_filter.mpr
    ⟨mem_primes.mpr ⟨h₁,h₂,h₃.trans (Nat.pow_le_pow_left hl 3)⟩,hs⟩)]
  linarith only [he,h₀]

theorem Scale.low (h : Scale A t) (hl : A*t ≤ r) (hu : r < 2*A*t)
    (hi : first n r) (hf : ¬plentiful A n r) :
    Real.log t * ∑ p ∈ sector A t, rate n p ≤ 2 := by
  have he := sum_le_sum (fun p hp => h.primeCost hl (p:=p) hp n)
  rw [← mul_sum,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,
    filter_mem_eq_inter,sum_const,nsmul_eq_mul,← mul_sum] at he
  have ht := h.log
  have ha : (↑(sector A t ∩ available n r).card:ℝ) ≤ (available n r).card :=
    by exact_mod_cast card_le_card inter_subset_right
  have hb : ∑ p ∈ sector A t ∩ reds (8*n+1), Real.log p ≤ (t:ℝ)^3 := by
    apply le_trans _ ((reds_log (by omega : 0 < 8*n+1)).trans (h.heightM hl hu hi))
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.one_lt.le)
  apply le_of_mul_le_mul_left _ (by have := h.tp; positivity : (0:ℝ)<3*(t:ℝ)^3)
  linarith only [he,hb,mul_le_mul_of_nonneg_left ha ht.le,h.few hl hu hf,
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 3]

theorem Scale.bias_large (h : Scale A t) (hl : A*t ≤ r) (hu : r < 2*A*t)
    (hi : first n r) (hf : ¬plentiful A n r) :
    1 ≤ |drift (sector A t) n| * Real.log t := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (neg_le_abs _) h.log.le)
  simp only [drift,RootMoment.bias_eq,sum_sub_distrib]
  linarith only [h.low hl hu hi hf,h.weight.1]

end
end A262954.Shorten
