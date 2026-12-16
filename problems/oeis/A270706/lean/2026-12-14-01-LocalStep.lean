import LocalLoss
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma grow15 {p t x y : ℝ} (hp : 7 ≤ p) (htp : t*p ≤ 4) (hx : 0 ≤ x)
    (h : (1+46/(25*p))*x ≤ y) :
    (1+47/8*t)*x^15 ≤ (1-t)*y^15 := by
  have hp0 : 0 < p := by linarith
  have ht' : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have ht1 : 0 ≤ 1-t := by linarith [show 4/p ≤ 1 by field_simp;linarith]
  have h1 : 1+47/8*t ≤ (1-t)*(1+46/(25*p))^15 := by
    apply le_trans _ ((grow hp).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) (by positivity)))
    field_simp;linarith
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x^15)).trans
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) ht1

lemma low {a b T t p x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hi : p ≥ 13 ∨ p = 7 ∧ 7*t ≤ 2)
    (hx : 0 ≤ x) (h : (1+46/(25*p))*x ≤ y)
    (hy : 1 ≤ y) (hb : Ready b T x) :
    Ready a (T*(1-t)) y := by
  obtain ⟨ht1,hc⟩ := improved hp htp hi
  have h1 : 0 ≤ 1-t := by linarith
  have hm := mul_nonneg hT h1
  have h2 : 1+x^15 ≤ (1-t)*(1+y^15) := by
    by_cases hh : 1 ≤ 47/8*x^15
    · nlinarith [grow15 hp htp hx h]
    · nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := 15)) h1]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun _ => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := 15)) hm]
  · linarith [(abs_le.mp hb.1).2,mul_le_mul_of_nonneg_left h2 hT]
  by_cases h9 : 9/10 ≤ x
  · apply hab.trans ((hb.2 h9).trans ?_)
    rw [mul_assoc T]
    apply mul_le_mul_of_nonneg_left _ hT
    have hp0 : 0 < p := by linarith
    have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) h1
    rw [mul_pow] at hg
    linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^3)]
  have hi' := pow_le_pow_left₀ hx (le_of_not_ge h9) 15
  have h3 : 1+x^15 ≤ (1-t)*(2*y^3) := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := 3)) h1]
  linarith [(abs_le.mp hb.1).2,mul_le_mul_of_nonneg_left h3 hT]

end
end A270706.Refine
