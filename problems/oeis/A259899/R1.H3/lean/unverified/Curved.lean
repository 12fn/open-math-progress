import SwitchErr
namespace HeightSwitch.Four
noncomputable section

lemma convex {A B D x y z c e : ℝ} (ha : 0 < A) (hb : A < B) (hd : B < D)
    (hx : c-e ≤ A*x) (hy : B*y ≤ c+e) (hz : c-e ≤ D*z)
    (he : (D-A)*y = (D-B)*x+(B-A)*z) :
    (c-e)*((B-A)*(D-B)) ≤ 2*e*(A*D) := by
  have hp : 0 < B := ha.trans hb
  have hq : 0 < D := hp.trans hd
  have ht : 0 < D-A := sub_pos.mpr (hb.trans hd)
  apply le_of_mul_le_mul_left _ ht
  have h₁ := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (D-B)*B*D from mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) hp.le) hq.le)
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ (D-A)*A*D by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ (B-A)*A*B from mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) ha.le) hp.le)
  linarith only [h₁,h₂,h₃,congrArg (fun t => t*A*B*D) he]

def huge : ℝ := (10^125)^4
lemma huge_pos : 0 < huge := by unfold huge; positivity

lemma strong {L d : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) :
    eps L < 0.01 ∧ 18*eps L*(L+d)^2 < 0.07*d^2 := by
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have hc := Uniform.cpos
  have h₁ : 100*Uniform.C < 0.01*huge^2 := by norm_num [Uniform.C,huge]
  have h₂ : 1800*Uniform.C < 0.07*(huge/2)^2 := by norm_num [Uniform.C,huge]
  have hh : huge/2*(L+d) ≤ L*d := by
    linarith only [mul_le_mul_of_nonneg_right hl hD.le,mul_le_mul_of_nonneg_left hd hL.le]
  unfold eps
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [h₁,pow_le_pow_left₀ huge_pos.le hl 2]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have hh' := huge_pos
  linarith only [mul_lt_mul_of_pos_right h₂ (show 0 < (L+d)^2 by positivity),
    pow_le_pow_left₀ (by positivity) hh 2]

lemma curved {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ (L+d)^2*x) (hy : (L+2*d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+3*d)^2*z) :
    d*(4*y-3*x-z) - 2*(L+d)*(z-2*y+x) ≠ 0 := by
  intro h
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have h₁ : d*(L+d) ≤ (L+2*d)^2-(L+d)^2 := by nlinarith [mul_pos hL hD]
  have h₂ : d*(L+d) ≤ (L+3*d)^2-(L+2*d)^2 := by nlinarith [mul_pos hL hD]
  have hp : 0 < d*(L+d) := by positivity
  have h₃ : ((L+3*d)^2-(L+d)^2)*y =
      ((L+3*d)^2-(L+2*d)^2)*x+((L+2*d)^2-(L+d)^2)*z := by
    linear_combination d*h
  have h₄ := convex (by positivity : 0 < (L+d)^2)
    (by linarith only [hp,h₁] : (L+d)^2 < (L+2*d)^2)
    (by linarith only [hp,h₂] : (L+2*d)^2 < (L+3*d)^2) hx hy hz h₃
  obtain ⟨h₅,h₆⟩ := strong hl hd
  have h₇ := mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)
  have h₈ : (L+d)^2*(L+3*d)^2 ≤ (L+d)^2*(3*(L+d))^2 := by gcongr; linarith
  have he : 0 < eps L := by unfold eps; have := Uniform.cpos; positivity
  linarith only [h₄,mul_le_mul (show 0.07 ≤ c-eps L by linarith) h₇
      (mul_pos hp hp).le (by linarith),
    mul_le_mul_of_nonneg_left h₈ he.le,mul_lt_mul_of_pos_right h₆ (show 0 < (L+d)^2 by positivity)]

end
end HeightSwitch.Four
