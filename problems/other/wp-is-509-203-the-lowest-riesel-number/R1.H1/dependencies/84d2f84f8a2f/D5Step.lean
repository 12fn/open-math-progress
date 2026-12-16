import D5Basics
namespace RieselBatch

theorem digit_step {k T b i a u D A v : ℕ} (ht : 0<T) (h : SecondDigit k T b i a u D)
    (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) :
    ∃ D', SecondDigit k T b (i+1) A v D' := by
  let j := i+1
  have he : v+j*b*a=T*D := by rw [← h.1, hv]; unfold j; ring
  have eq : k*v+j*b*A+T*(j*b^2*v) = T*(k*D) := calc
    _ = k*v+j*b*(T*b*v+A) := by ring
    _ = k*(v+j*b*a) := by rw [← hA]; ring
    _ = _ := by rw [he]; ring
  have hd : j*b^2*v ≤ k*D := by
    apply Nat.le_of_mul_le_mul_left _ ht
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hd
  rw [hd,mul_add T] at eq
  have hx : k*v+j*b*A=T*d := by omega
  refine ⟨d,hx,?_⟩
  have hv0 : k*v+j*b*A ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr ⟨d,hx⟩
  have hA0 : k*a ≡ A [MOD T] := by
    have : T*b*v ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr ⟨b*v,by ring⟩
    simpa only [hA,zero_add] using this.add_right A
  have hg : k*(k*D) ≡ squaresThrough i*b^3*A [MOD T] := by
    apply (h.2.mul_left k).trans
    rw [show k*(squaresThrough i*b^3*a) = squaresThrough i*b^3*(k*a) by ring]
    exact hA0.mul_left _
  rw [hd] at hg
  calc
    _ ≡ k*d+j*b^2*(k*v+j*b*A) [MOD T] := by
      simpa using ((hv0.mul_left (j*b^2)).add_left (k*d)).symm
    _ = k*(j*b^2*v+d) + j^2*b^3*A := by ring
    _ ≡ squaresThrough i*b^3*A+j^2*b^3*A [MOD T] := hg.add_right _
    _ = _ := by rw [squaresThrough]; unfold j; ring

end RieselBatch
#print axioms RieselBatch.digit_step
