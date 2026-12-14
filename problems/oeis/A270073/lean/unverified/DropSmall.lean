import DropLarge
namespace FourSquareRefinement.Path
open Point

lemma roundB {p : Point} (hq : p.Q=0) (hw : p.w≠0) (hp : 0 ≤ p.x*p.y)
    (hsmall : p.x*p.y ≤ p.w^2) :
    ∃ j : ℤ, j^2 ≤ 4*p.N ∧ 4*(shear p j .b).z^2 ≤ p.w^2 := by
  obtain ⟨j,hj⟩ := rounded (show 2*p.w≠0 by omega) p.t
  have ht : (p.t-j*(2*p.w))^2 ≤ p.w^2 := by linarith
  refine ⟨j,param (by omega : 2*p.w≠0) (tBound hq) (ht.trans (squares p).2.2.2.1),?_⟩
  have he : 2*(shear p j .b).z*p.w=(p.t-j*(2*p.w))^2-p.x*p.y := by
    simp only [shear]
    unfold Q at hq
    linear_combination hq
  have h₁ : -p.w^2 ≤ 2*(shear p j .b).z*p.w := by rw [he]; nlinarith
  have h₂ : 2*(shear p j .b).z*p.w ≤ p.w^2 := by rw [he]; linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hw)
  linear_combination mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)

lemma dropSmall {p : Point} (hq : p.Q=0) (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hw : p.y ≤ |p.w|) (hz : |p.w| ≤ p.z) (hne : p.w≠0) : Drop p := by
  have h₁ : p.x^2 ≤ p.y^2 := by gcongr
  have h₂ : p.y^2 ≤ p.w^2 := by rw [← sq_abs p.w]; gcongr; omega
  have h₃ : p.w^2 ≤ p.z^2 := by rw [← sq_abs p.w]; gcongr
  have hxy := mul_nonneg hx (hx.trans hy)
  obtain ⟨j,hj,h⟩ := roundB hq hne hxy (by nlinarith)
  exact ⟨_,(glide p j .b hj).mono le_rfl (by decide),hxy,by
    simp only [shear,N] at h ⊢
    linarith only [h,h₁,h₂,h₃,sq_nonneg p.w]⟩

lemma dropZeroX {y z w t : ℤ} (hq : (Point.mk 0 y z w t).Q=0)
    (hw : |w| ≤ y) (hz : |w| ≤ z) (hne : w≠0) : Drop ⟨0,y,z,w,t⟩ := by
  let p := Point.mk 0 y z w t
  obtain ⟨j,hj,h⟩ := roundB hq hne (by simp) (by simp [sq_nonneg])
  have h₁ : w^2 ≤ y^2 := by rw [← sq_abs]; gcongr
  have h₂ : w^2 ≤ z^2 := by rw [← sq_abs]; gcongr
  obtain ⟨k,hk⟩ := rounded (by omega : 2*w≠0) y
  have h₃ : (y-k*(2*w))^2 ≤ w^2 := by linarith
  have hu : (-k)^2 ≤ 4*p.N := by
    rw [neg_sq]
    exact param (by omega : 2*w≠0) (squares p).2.1 (h₃.trans (squares p).2.2.2.1)
  refine ⟨_,((glide p j .b hj).trans (glide _ (-k) .c hu)).mono le_rfl (by decide),?_,?_⟩
  · simp [p,shear]
  simp only [p,shear,N,mul_zero,sub_zero] at h ⊢
  linarith only [h,h₁,h₂,h₃,sq_nonneg w]

end FourSquareRefinement.Path
