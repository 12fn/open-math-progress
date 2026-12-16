import Flip
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma decay {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 2 < d) :
    2*w L d ≤ L*(taper L (d-2) - taper L d) := by
  have h0 : (0:ℝ) < d := by positivity
  have hd2 : 0 < d-2 := by omega
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (↑(d-2:ℕ):ℝ)/d)
  rw [Real.log_div (by positivity) (by positivity),Nat.cast_sub (by omega : 2 ≤ d),
    Nat.cast_ofNat] at h1
  have hh : 2/(d:ℝ) ≤ log d - log ((d:ℝ)-2) := by
    have h2 : ((d:ℝ)-2)/d = 1-2/(d:ℝ) := by field_simp
    linarith
  have h3 := Real.add_one_le_exp ((log d - log (↑(d-2:ℕ):ℝ))/L)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ taper L d by unfold taper;positivity)
  rw [show Real.exp _ * taper L d = taper L (d-2) by
    rw [taper,taper,←Real.exp_add];congr 1;ring] at h4
  rw [Nat.cast_sub (by omega : 2 ≤ d),Nat.cast_ofNat] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hL.le
  have h6 := mul_le_mul_of_nonneg_right hh (show 0 ≤ taper L d by unfold taper;positivity)
  rw [←mul_assoc,mul_add,mul_div_cancel₀ _ hL.ne'] at h5
  unfold w
  rw [div_mul_eq_mul_div,mul_div_assoc] at h6
  linarith

lemma odd_abs (d : ℕ) : |(chi d:ℝ)| = if d%2 = 0 then 0 else 1 := by
  unfold chi
  split_ifs <;> first | norm_num1;done | omega

lemma T_step (L : ℝ) (d : ℕ) :
    T L 1 (d+1) = T L 1 d + if (d+1)%2 = 0 then 0 else w L (d+1) := by
  rw [T,T,add_last,odd_abs]
  split <;> simp

lemma T_mono (L : ℝ) (P : ℕ) : Monotone (T L P) := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
      mem_den.mpr ⟨⟨(mem_den.mp hd).1.1,(mem_den.mp hd).1.2.trans h⟩,(mem_den.mp hd).2⟩)
    (fun d _ _ => mul_nonneg (abs_nonneg _) (w_nn ..))

lemma T_upper {L : ℝ} (hL : 0 < L) (D : ℕ) : T L 1 D ≤ 1+L/2 := by
  have h (k : ℕ) : T L 1 (2*k+1) ≤ 1+L/2*(1-taper L (2*k+1)) := by
    induction k with
    | zero =>
      have h0 : T L 1 0 = 0 := by simp [T,denoms]
      rw [T_step]
      simp [h0,w_one,taper]
    | succ k ih =>
      have hd := decay hL (d := 2*k+3) (by omega)
      rw [show 2*k+3-2=2*k+1 by omega] at hd
      rw [show 2*k.succ+1=2*k+3 by omega,T_step,T_step,if_pos (by omega),if_neg (by omega)]
      linarith
  apply (T_mono L 1 (show D ≤ 2*D+1 by omega)).trans ((h D).trans ?_)
  have hp : 0 ≤ taper L (2*D+1) := by unfold taper;positivity
  nlinarith



lemma T_pair {L : ℝ} (hL : 0 < L) (D : ℕ) :
    (∑ d ∈ Icc 1 D, w L d) + (if D%2 = 0 then 0 else w L D) ≤ 2*T L 1 D := by
  induction D with
  | zero => simp [T,denoms]
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega),T_step]
    by_cases hd : (d+1)%2 = 0
    · rw [if_pos hd]
      rw [if_neg (show ¬d%2 = 0 by omega)] at ih
      linarith [w_mono hL (show 0 < d by omega) (Nat.le_succ _)]
    rw [if_neg hd]
    rw [if_pos (show d%2 = 0 by omega)] at ih
    linarith

lemma T_lower {L : ℝ} (hL : 0 < L) (D : ℕ) :
    taper L (D+1) * log (↑(D+1:ℕ):ℝ) ≤ 2*T L 1 D := by
  have h := log_add_one_le_harmonic D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  apply le_trans _ (T_pair hL D)
  apply le_trans _ (le_add_of_nonneg_right (by split;exact le_rfl;exact w_nn ..))
  rw [Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left h (by unfold taper;positivity : 0 ≤ taper L (D+1))).trans
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  simp only [w,one_div,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (taper_mono hL h1 (by omega)) (by positivity)

end
end A270706.Interval
