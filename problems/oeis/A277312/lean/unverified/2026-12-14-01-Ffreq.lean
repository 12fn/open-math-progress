import Ffactor
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sound_level : ∀ᶠ R : ℕ in atTop, (R:ℝ)^16 ≤ Real.log (sizeR R) := by
  filter_upwards [eventually_ge_atTop 2,log_error (c:=1) one_pos 1,
    log_size_top.eventually (eventually_gt_atTop 0)] with R hr he hx
  refine (Real.log_le_log_iff (by positivity) hx).mp ?_
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [he,loglog_range R,Nat.cast_nonneg (α:=ℝ) R]

lemma uniform_count {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∀ l ≤ R,
      Nat.Prime l → Sound R l →
      (t-t^2) * (Real.log (Real.log p) / ((l-1:ℕ):ℝ)) - 40 * Real.log R ≤ t * cnt l k := by
  let f := fun (_ l q : ℕ) => if q%l=1 then -t else 0
  apply (uniform_additive f (by intro R l q; unfold f; split <;> linarith)).imp
  filter_upwards [eventually_ge_atTop 3,sound_level,size_tendsto.eventually (eventually_ge_atTop 3)]
    with R hr hsize hX p hp hs h k hk he l hl hlp hsound
  have hR : (3:ℝ) ≤ R := by exact_mod_cast hr
  have hlog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  let A := (Nat.primesLE (sizeR R)).filter fun q => q%l=1
  have hv := h k hk he l (mem_Icc.mpr ⟨hlp.pos,hl⟩)
  have hd : drift R (f R l) = (Real.exp (-t) - 1) * mass A := by
    unfold drift mass A
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q _
    unfold f
    by_cases h : q%l=1 <;> simp [h,div_eq_mul_inv]
    ring
  rw [hd] at hv
  unfold f at hv
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hv
  have h1 := hsound.full_mertens hlp (by linarith) hX hsize
  have hx : p ≤ sizeR R := by have ha := scale_le p; rw [hs] at ha; omega
  have hgt : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hh := Real.log_le_log hgt (Real.log_le_log
    (by exact_mod_cast hp.pos : (0:ℝ) < p) (Nat.cast_le.mpr hx))
  have ha : Real.log (Real.log p) / ((l-1:ℕ):ℝ) - 27 * Real.log R ≤ mass A := by
    have := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (l-1))
    exact le_trans (by linarith only [this,hlog]) h1
  have h2 : t-t^2 ≤ 1 - Real.exp (-t) := by
    have hx := Real.abs_exp_sub_one_sub_id_le (x:=-t) (by rwa [abs_neg,abs_of_pos ht])
    linarith only [(abs_le.mp hx).2]
  have hpos : 0 ≤ t-t^2 := by nlinarith
  have hle : t-t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  unfold cnt
  linarith only [hv,hlog,mul_le_mul_of_nonneg_left ha hpos,
    mul_le_mul_of_nonneg_right h2 (mass_nonneg A),
    mul_le_mul_of_nonneg_right hle (log_nat_nonneg R)]
#print axioms uniform_count
end OMA.A277312
