import Explicit
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma rel_grow {w W p L : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hL : 0 < L)
    (h : w*(1+5/(13*p)) ≤ W) :
    (1+21/(5*p))^4 * rel w L ≤ rel W L := by
  have hp0 : 0 < p := by linarith
  have hb : (1+21/(5*p))^4 ≤ (1+5/(13*p))^44 := by
    have h1 := one_add_mul_le_pow (a := 5/(13*p)) (by
      have : (0:ℝ) < 5/(13*p) := by positivity
      linarith) 11
    rw [show 44 = 11*4 by decide,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ h1
    push_cast;field_simp;linarith
  calc
    _ ≤ (1+5/(13*p))^44*rel w L := mul_le_mul_of_nonneg_right hb (rel_nn ..)
    _ = 4*((1+5/(13*p))*(44*w/L))^44 := by unfold rel;rw [mul_pow,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hL.le

lemma rel_rational {p : ℝ} (hp : 7 ≤ p) :
    1+12/p ≤ (1-4/p)*(1+21/(5*p))^4 := by
  have hp0 : 0 < p := by linarith
  field_simp
  apply sub_nonneg.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
  ring_nf
  positivity

lemma rel_factor {p t f F : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hf : 0 ≤ f) (hF : (1+21/(5*p))^4*f ≤ F) :
    (1+3*t)*f ≤ (1-t)*F ∧ (4 ≤ F → 1+f ≤ (1-t)*(1+F)) := by
  have ht7 : 7*t ≤ 4 := by nlinarith
  have ht1 : 0 < 1-t := by linarith
  have hp0 : 0 < p := by linarith
  have ht' : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have h : 1+3*t ≤ (1-t)*(1+21/(5*p))^4 := by
    apply le_trans _ ((rel_rational hp).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) (by positivity)))
    field_simp;linarith
  have h1 := (mul_le_mul_of_nonneg_right h hf).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF ht1.le :
      (1-t)*(1+21/(5*p))^4*f ≤ (1-t)*F)
  refine ⟨h1,fun h4 => ?_⟩
  by_cases hh : 1 ≤ 3*f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h4 ht1.le]

end
end A270706.Grid
