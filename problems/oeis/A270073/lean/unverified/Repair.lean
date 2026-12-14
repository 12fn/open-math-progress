import Walking
namespace FourSquareRefinement.Path
open Point
variable {l m Z W T : ℤ}

lemma ceilingPair (hw : 0 < W) (hm : W ≤ m) :
    ∃ j : ℤ, 0 < j ∧ m ≤ 2*j*W ∧ 2*j*W ≤ 2*m := by
  rcases le_or_gt m (2*W) with h|h
  · exact ⟨1,by decide,by linarith,by linarith⟩
  let j := m/(2*W)+1
  have h₀ := Int.emod_nonneg m (by omega : 2*W≠0)
  have h₁ := Int.emod_lt_of_pos m (by omega : 0<2*W)
  have h₂ := Int.emod_add_mul_ediv m (2*W)
  exact ⟨j,by unfold j; have := Int.ediv_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ 2*W); omega,
    by unfold j; linarith,by unfold j; linarith⟩

lemma repairSorted (hl : 0<l) (hm : l ≤ m) (hw : 0 < W) (hz : W ≤ Z)
    (he : 2*Z*W=T^2+l*m) (ht : 4*T^2 ≤ m^2) :
    ∃ q, Walk (Point.mk l (-m) Z W T).N 1 ⟨l,-m,Z,W,T⟩ q ∧
      0 ≤ q.x*q.y ∧ q.N ≤ (Point.mk l (-m) Z W T).N := by
  have hmw : W ≤ m := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hz hw.le,mul_le_mul_of_nonneg_right hm (hl.le.trans hm)]
  obtain ⟨j,hj,h₁,h₂⟩ := ceilingPair hw hmw
  have hj' : j ≤ m := by nlinarith
  have hu : j*l ≤ 2*Z := by
    apply le_of_mul_le_mul_left _ hw
    nlinarith only [he,sq_nonneg T,mul_le_mul_of_nonneg_left h₂ hl.le]
  have hsmall : (Z-j*l)^2 ≤ Z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu (mul_pos hj hl).le]
  have hsm : (-m+2*j*W)^2 ≤ m^2 := by nlinarith
  refine ⟨_,glide _ j .c ?_,?_,?_⟩
  · simp only [N,neg_sq]
    nlinarith [sq_nonneg Z,sq_nonneg W,sq_nonneg l]
  · exact mul_nonneg hl.le (by simp only [shear]; linarith)
  · simp only [shear,N,neg_sq]
    linarith

end FourSquareRefinement.Path
