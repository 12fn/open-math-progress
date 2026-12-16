import RunClass
namespace FourSquareRefinement.Cornacchia

lemma aligned {a b s t : ℤ} (hc : IsCoprime a b) (ht : t≠0) (hle : |t| ≤ |b|)
    (he : a*t=s*b) : (s=a ∧ t=b) ∨ (s= -a ∧ t= -b) := by
  have hb : b≠0 := by
    intro h
    rw [h,abs_zero] at hle
    exact (abs_pos.mpr ht).not_ge hle
  obtain ⟨z,hz⟩ := hc.symm.dvd_of_dvd_mul_left (z:=t) (by rw [he]; exact dvd_mul_left _ _)
  have hp : z ≠ 0 := by intro h; rw [h,mul_zero] at hz; contradiction
  have hm : |z| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hb)
    rw [← abs_mul,← hz,mul_one]; exact hle
  have hs : s=a*z := by
    apply mul_right_cancel₀ hb
    rw [← he,hz]; ring
  have : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hm
  rcases (show z=1 ∨ z= -1 by omega) with h|h
  · exact .inl (by simp [hs,h,hz])
  · exact .inr (by simp [hs,h,hz])

lemma narrow {n A X d N Y D : ℤ} (hA : 0<A) (hn : 0<n) (hD : 5 ≤ D) (_hd : 0<d)
    (h : n=d*N) (he : A*n=X^2+D*(d*Y)^2) : 4*Y^2*(A*n)<(A*N)^2 := by
  have h₁ : 4*(d*Y)^2 < A*n := by nlinarith [sq_nonneg X,mul_pos hA hn]
  have h₂ := mul_lt_mul_of_pos_right h₁ (mul_pos hA hn)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
  rw [h] at h₂ ⊢
  linarith

lemma smallFirst {A n D X b : ℤ} (hD : 0 < D) (hb : b≠0)
    (he : A*n=X^2+D*b^2) : X^2 < A*n ∧ D*b^2 ≤ A*n := by
  constructor <;> linarith [mul_pos hD (sq_pos_of_ne_zero hb),sq_nonneg X]

end FourSquareRefinement.Cornacchia
