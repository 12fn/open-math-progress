import Main
import Mathlib
namespace Pent
open Real
noncomputable section

theorem mono_f {x y : ℝ} (lo : 19/10 ≤ x) (lt : x < y) : f x < f y := by
  have sx : 3 < x^2 := by nlinarith
  have sy : 3 < y^2 := by nlinarith
  have sxy : 0 < x*y := mul_pos (by linarith) (by linarith)
  have h : 0 < (y+x)*(x^2+y^2-4) + (y^2+x*y+x^2-4) :=
    add_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply sub_pos.mp
  rw [show f y-f x = (y-x)*((y+x)*(x^2+y^2-4)+(y^2+x*y+x^2-4)) by unfold f; ring]
  exact mul_pos (sub_pos.mpr lt) h

theorem trig_root : Root (2*cos (π/15)) := by
  let q := 2*cos (π/15)
  have low : 19/10 ≤ q := by
    unfold q
    nlinarith [one_sub_sq_div_two_le_cos (x := π/15),pi_pos,pi_lt_four]
  have h := cos_add_cos (5*(π/15)) (π/15)
  rw [show (5*(π/15)+π/15)/2 = 3*(π/15) by ring,
      show (5*(π/15)-π/15)/2 = 2*(π/15) by ring,
      show 5*(π/15) = π/3 by ring, cos_pi_div_three,cos_three_mul,cos_two_mul] at h
  have eq : f q = 0 := by
    apply (mul_eq_zero.mp (show (q-1)*f q = 0 by
      unfold q f
      linear_combination -2*h)).resolve_left
    linarith
  have e1 : f bot < 0 := by norm_num [f,bot]
  have e2 : 0 < f top := by norm_num [f,top]
  refine ⟨eq,?_,?_⟩
  · change bot ≤ q
    by_contra! lt
    linarith [mono_f low lt]
  · change q ≤ top
    by_contra! lt
    linarith [mono_f (show 19/10 ≤ top by norm_num [top]) lt]

theorem pentagons_in_triangle :
    let q := 2*cos (π/15)
    IsGreatest {v | Possible v} ((3*q^3+11*q^2-11*q-38)/10) := by
  dsimp only
  convert sharp _ trig_root using 1
  unfold target
  ring
#print axioms pentagons_in_triangle

end
end Pent
