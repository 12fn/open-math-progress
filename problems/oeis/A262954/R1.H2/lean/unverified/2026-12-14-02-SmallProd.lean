import Reciprocal
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem cost_prime (hp : p.Prime) (k n : ℕ) :
    -(score p)-256*entry p ≤ Real.log (factor n p k) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hs : 0 ≤ score p := div_nonneg (price_nn p) hpos.le
  by_cases hl : 8 ≤ p
  · have hr : (8:ℝ) ≤ p := by exact_mod_cast hl
    let x := -(score p) - 4*entry p
    have hx : x ≤ 0 := by unfold x;linarith [entry_nn p]
    have hh : -(4/(p:ℝ)) ≤ x := by
      have hh : price p ≤ 3 := by unfold price; split <;> norm_num
      unfold x score entry
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]
    have hy : -1/2 ≤ x := by apply le_trans _ hh;field_simp;linarith
    have hv : x^2 ≤ 16*entry p := by
      apply le_trans (b:= (4/(p:ℝ))^2)
      · nlinarith
      rw [entry,div_pow,div_pow];exact le_of_eq (by ring)
    apply le_trans _ (Real.log_le_log (by linarith : 0 < 1+x) (by
      unfold x
      linarith only [rate_floor hp hl k n] : 1+x ≤ (factor n p k:ℝ)))
    have he := log_floor hy
    unfold x at he hv
    linarith only [he,hv,entry_nn p]
  have ht : (1:ℝ)/5 ≤ factor n p k := by
    have hv : (((1/5:ℚ)):ℝ) ≤ factor n p k := Rat.cast_le.mpr (factor_lower hp n k).1
    norm_num at hv
    exact hv
  have hh : (4:ℝ) ≤ 256*entry p := by
    have h : (p:ℝ) ≤ 8 := by exact_mod_cast le_of_not_ge hl
    unfold entry; field_simp; nlinarith
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1/5) ht
  rw [one_div, Real.log_inv] at h
  linarith only [h,hh,hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

theorem small_prod (hy : 2 ≤ Y) (f : ℕ → ℕ) (n : ℕ) :
    -558 - 1.5*Real.log (Real.log Y) ≤ Real.log (mass (primitiveWeight n) (allP Y) f) := by
  change _ ≤ Real.log ((∏ p ∈ allP Y,factor n p (f p):ℚ):ℝ)
  have hp (p : ℕ) (h : p ∈ allP Y) : (factor n p (f p):ℝ) ≠ 0 := by
    have hh : (0:ℚ) < factor n p (f p) := lt_of_lt_of_le
      (by norm_num : (0:ℚ)<1/5) (factor_lower (mem_allP.mp h).1 _ _).1
    exact (Rat.cast_pos.mpr hh).ne'
  push_cast
  rw [Real.log_prod hp]
  apply le_trans _ (sum_le_sum fun p h => cost_prime (mem_allP.mp h).1 (f p) n)
  rw [sum_sub_distrib,sum_neg_distrib,← mul_sum]
  have he := var_max (by decide : 0<1) (show allP Y ⊆ Ioc 1 Y by
    intro p h
    exact mem_Ioc.mpr ⟨(mem_allP.mp h).1.one_lt,(mem_allP.mp h).2⟩)
  norm_num [variance] at he
  linarith only [reciprocal hy,he]
end
end A262954.Typical
