import ChargeCost
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def bell (x : ℝ) := max 0 x ^ 11

theorem tangent11 (hu : 0≤u) (hv : 0≤v) :
    11*u*v^10 - 10*v^11 ≤ u^11 := by
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv]
    simpa using pow_nonneg hu 11
  have hm := one_add_mul_le_pow (a:=u/v-1)
    (by linarith [div_nonneg hu hv.le]) 11
  rw [add_sub_cancel,div_pow,le_div_iff₀ (by positivity)] at hm
  norm_num at hm
  apply le_trans _ hm
  field_simp
  linarith

theorem compare11 {f g A B : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hf : 0≤f) (hg : 0≤g) (ha : 0<A) (hb : 0≤B) (he : A*f^11 ≤ B*g^10) :
    A*(11*f*u*v^10 - 10*g*v^11) ≤ B*u^11 := by
  rcases hg.eq_or_lt with hg|hg
  · rw [← hg,zero_pow (by decide : 10≠0),mul_zero] at he
    have h : f=0 := by
      by_contra hn
      have := hf.lt_of_ne (Ne.symm hn)
      exact he.not_gt (by positivity)
    rw [← hg,h];simpa using mul_nonneg hb (pow_nonneg hu 11)
  have hm := mul_le_mul_of_nonneg_left (tangent11 (u:=f*u/g) (by positivity) hv)
    (show 0≤A*g by positivity)
  rw [div_pow,mul_pow,← mul_div_assoc (A*g),le_div_iff₀ (by positivity)] at hm
  have h : A*(11*f*u*v^10 - 10*g*v^11)*g^10 ≤ B*u^11*g^10 := by
    apply le_trans _ (show A*f^11*u^11 ≤ B*u^11*g^10 by
      rw [mul_right_comm B]
      exact mul_le_mul_of_nonneg_right he (pow_nonneg hu _))
    apply le_of_mul_le_mul_left _ hg
    calc
      _ = A*g * (11 * (f*u/g) * v^10 - 10*v^11) * g^11 := by field_simp
      _ ≤ _ := hm.trans_eq (by ring)
  exact le_of_mul_le_mul_right h (by positivity)

end
end A262954.Window
