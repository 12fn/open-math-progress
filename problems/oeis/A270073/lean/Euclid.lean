import Bridge
namespace FourSquareRefinement.Cornacchia

def first (R u v x y : ℤ) : ℤ × ℤ :=
  if _h : 0 < v ∧ R < v^2 then
    let s := first R v (u%v) y (x+(u/v)*y)
    (s.1,-s.2)
  else (v,y)
termination_by v.toNat
decreasing_by
  have := Int.emod_lt_of_pos u _h.1
  omega

lemma last {R u v x y i j : ℤ} (hu : R < u^2) (hu' : 0 < u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 < y) (hb : (i*u+j*v)^2 ≤ R) (hn : -i*x+j*y ≠ 0) :
    y ≤ |-i*x+j*y| := by
  have h₁ : -u < i*u+j*v := by nlinarith
  have h₂ : i*u+j*v < u := by nlinarith
  rcases lt_trichotomy i 0 with hi|hi|hi
  · have hj : 1 ≤ j := by
      by_contra! h
      have : i ≤ -1 := by omega
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show j ≤ 0 by omega) hv]
    exact le_trans (by nlinarith) (le_abs_self _)
  · subst i
    simp only [neg_zero,zero_mul,zero_add,abs_mul,abs_of_pos hy] at hn ⊢
    have : j ≠ 0 := fun e => hn (by simp [e])
    nlinarith [show 1 ≤ |j| by have := abs_pos.mpr this; omega]
  · have hj : j ≤ -1 := by
      by_contra! h
      have : 1 ≤ i := by omega
      nlinarith [mul_nonneg (show 0 ≤ j by omega) hv]
    exact le_trans (by nlinarith) (neg_le_abs _)

end FourSquareRefinement.Cornacchia
