import Price
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem balance (hn : 2 ≤ n) :
    (∑ p ∈ allP n, score p) - (∑ p ∈ allP n,loss p)*(1/Real.log n) ≤
      1.5*Real.log (Real.log n)+300-140*(1/Real.log n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h₂ : allP 2 = {2} := by decide
    rw [h₂,sum_singleton,sum_singleton,loss,mul_assoc]
    have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht : -1 ≤ Real.log (Real.log 2) := by
      have h := log_floor (le_refl (-(1:ℝ)/2))
      norm_num at h
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<1/2) hh]
    push_cast
    rw [mul_one_div_cancel (by linarith : Real.log 2 ≠ 0),mul_one,sub_self]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hh]
  | succ n hn ih =>
    have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
    have hxy : Real.log n ≤ Real.log ↑(n+1:ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
    have he := change hx hxy (log_upper (by omega : 0<n))
    have hh := hx.trans_le hxy
    rw [jump score (by omega),jump loss (by omega)]
    split
    · rw [add_mul,loss,mul_assoc (score _),mul_one_div_cancel hh.ne',mul_one]
      linarith only [he,ih]
    · linarith only [he,ih]

theorem reciprocal (hn : 2 ≤ n) :
    ∑ p ∈ allP n, score p ≤ 1.5*Real.log (Real.log n)+302 := by
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have hl := mul_le_mul_of_nonneg_right (log_upper (by omega : 0<n))
    (by positivity : 0 ≤ 1/Real.log n)
  rw [add_mul,mul_assoc,mul_one_div_cancel hx.ne',mul_one] at hl
  linarith only [hl,balance hn]

theorem rate_floor (hp : p.Prime) (hl : 8 ≤ p) (k n : ℕ) :
    1 - score p - 4 * entry p ≤ (factor n p k:ℝ) := by
  have hh : 1 ≤ price p := by unfold price;split <;> norm_num
  have hv : 0 ≤ score p := div_nonneg (price_nn p) (Nat.cast_nonneg _)
  have he := entry_nn p
  cases k with
  | zero => rw [factor_zero];push_cast;linarith
  | succ k =>
    by_cases hs : DivSum.valid 2 p
    · have hu := split_factor hp (by omega) hs n k
      have hz : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
      have ht : (((1-1/(p:ℚ)):ℚ):ℝ) ≤ (factor n p (k+1):ℝ) :=
        Rat.cast_le.mpr (by linarith only [hu,hz])
      push_cast at ht
      have : 1/(p:ℝ) ≤ score p := div_le_div_of_nonneg_right hh (by positivity)
      linarith
    have hi : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
    have hi' : 0 ≤ ratio n p (k+1)/p := div_nonneg hi (by positivity)
    have hq : (1+1/(p:ℚ))*(1-ratio n p 1) ≤ factor n p (k+1) := by
      rcases inert_factor hp (by omega) hs n k with ⟨_,h⟩|⟨_,h⟩ <;> linarith
    have ht : (((1+1/(p:ℚ))*(1-ratio n p 1):ℚ):ℝ) ≤ (factor n p (k+1):ℝ) :=
      Rat.cast_le.mpr hq
    rw [ratio,pow_one,pow_one] at ht
    push_cast at ht
    have h₁ : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid hp (by omega)).2.1
    have h₂ : ((blocked n p).card:ℝ) ≤ price p+1 := by
      unfold price
      split
      · linarith
      · rename_i h
        have hp' := hp.eq_two_or_odd.resolve_left (by omega)
        simp [DivSum.valid] at hs
        norm_num
        exact_mod_cast SplitSieve.bad_roots hp (by omega) n
    apply le_trans _ ht
    unfold score entry
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ hp'.le]
end
end A262954.Typical
