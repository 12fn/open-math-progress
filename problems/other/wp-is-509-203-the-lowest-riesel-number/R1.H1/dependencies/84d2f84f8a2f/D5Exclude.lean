import D5Bounds
namespace RieselBatch

theorem digit_exclude {k T b i v a c D : ℕ} (hk : 0<k) (ht : 0<T)
    (hb : 0<b) (hv : 0<v)
    (he : v+(i+1)*b*a=T*D)
    (hm : k*D ≡ squaresThrough i*b^3*a [MOD T])
    (ha : k*a+c=T*b*v)
    (h1 : 2*(k*v)<T)
    (h2 : 2*(i+1)^3*b^3*min a c<T) : False := by
  let j := i+1
  change v+j*b*a=T*D at he
  change 2*j^3*b^3*min a c<T at h2
  have hj : 0<j := Nat.succ_pos i
  have hsmall : 2*(j*b*min a c)<T := by
    apply lt_of_le_of_lt _ h2
    rw [← mul_assoc,← mul_assoc]
    have hj3 : j ≤ j^3 := by simpa using Nat.pow_le_pow_right hj (by decide : 1 ≤ 3)
    have hb3 : b ≤ b^3 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 3)
    gcongr
  have cd : c ≤ a := by
    by_contra! hh
    rw [min_eq_left hh.le] at hsmall
    have hD : 0<D := by by_contra! h; rw [show D=0 by omega,mul_zero] at he; omega
    have := Nat.le_mul_of_pos_right T hD
    have := Nat.le_mul_of_pos_left v hk
    omega
  rw [min_eq_right cd] at hsmall h2
  have left : k*v+j*b*(k*a)=T*(k*D) := calc
    _ = k*(v+j*b*a) := by ring
    _ = _ := by rw [he]; ring
  have right : j*b*c+j*b*(k*a)=T*(j*b^2*v) := calc
    _ = j*b*(k*a+c) := by ring
    _ = _ := by rw [ha]; ring
  have hc : k*v=j*b*c := by
    have a1 := Nat.modEq_zero_iff_dvd.mpr (show T ∣ k*v+j*b*(k*a) from ⟨_,left⟩)
    have a2 := Nat.modEq_zero_iff_dvd.mpr (show T ∣ j*b*c+j*b*(k*a) from ⟨_,right⟩)
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (a1.trans a2.symm)).eq_of_lt_of_lt (by omega) (by omega)
  have hc0 : 0<c := by
    have := Nat.mul_pos hk hv
    by_contra! hc'
    rw [show c=0 by omega,mul_zero] at hc
    omega
  have hd : k*D=j*b^2*v := by
    apply Nat.eq_of_mul_eq_mul_left ht
    rw [← left,← right,hc]
  have hz : squaresThrough (i+1)*b^3*c ≡ 0 [MOD T] := by
    have q : k*(k*D) = j^2*b^3*c := by
      rw [hd, show k*(j*b^2*v) = j*b^2*(k*v) by ring,hc]
      ring
    have r : k*a+c ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr ⟨b*v,by rw [ha,mul_assoc]⟩
    calc
      _ = k*(k*D)+squaresThrough i*b^3*c := by rw [q,squaresThrough]; unfold j; ring
      _ ≡ k*(squaresThrough i*b^3*a)+squaresThrough i*b^3*c [MOD T] :=
        (hm.mul_left k).add_right _
      _ = squaresThrough i*b^3*(k*a+c) := by ring
      _ ≡ 0 [MOD T] := by simpa using r.mul_left (squaresThrough i*b^3)
  have hs : 0<squaresThrough (i+1) := by rw [squaresThrough]; positivity
  have lt : squaresThrough (i+1)*b^3*c<T := by
    have := squaresThrough_le (i+1)
    change squaresThrough (i+1) ≤ j^3 at this
    have := this.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)) h2
  exact lt.not_ge (Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp hz))

end RieselBatch
#print axioms RieselBatch.digit_exclude
