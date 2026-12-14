import SmallBase
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

structure Center (q r A w d e : ℕ) : Prop where
  pos : 1 ≤ w
  bound : w ≤ A
  left : d ≤ A
  right : e ≤ A
  nl : d ≠ 4
  nr : e ≠ 4
  mixed : w ≠ 1 → d=0 ∧ e=0
  div : r ∣ q*w+d+e-2

theorem Center.flip (H : Center q r A w d e) : Center q r A w e d :=
  ⟨H.pos,H.bound,H.right,H.left,H.nr,H.nl,fun h => (H.mixed h).symm,by
    rw [show q*w+e+d-2=q*w+d+e-2 by omega];exact H.div⟩

theorem small_multiple (hp : 0 < x) (hd : y ∣ x) (hu : x < 2*y) : x=y := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hp
  by_cases he : j=1
  · simp [he]
  have hh := Nat.mul_le_mul_left y (show 2 ≤ j by omega)
  omega

theorem no_pure (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 d e) (I : Center r q A 1 e f) : False := by
  have hd := H.left
  have he := H.right
  have hf := I.right
  have ha := H.div
  have hb := I.div
  rw [mul_one] at ha hb
  have hh := small_multiple (by omega) ha (by omega)
  have := small_multiple (by omega) hb (by omega)
  exact H.nl (by omega)

theorem no_mixed (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A w d e) (I : Center r q A 1 e f) (hw : w ≠ 1) (hf : f=0) :
    False := by
  obtain ⟨rfl,rfl⟩ := H.mixed hw
  subst f
  have hh : r ∣ q*w-2 := by simpa using H.div
  have hi : q ∣ r-2 := by simpa using I.div
  obtain ⟨m,hm⟩ := hi
  have hp := H.pos
  have hu := H.bound
  have h0 := Nat.mul_le_mul_left q hp
  have ha := Nat.le_of_dvd (show 0 < q*w-2 by omega) hh
  have hb : m ≤ w := Nat.le_of_mul_le_mul_left (by omega : q*m ≤ q*w) (by omega)
  have hc : r ∣ 2*(w+m) := by
    have hd := Nat.dvd_sub (dvd_mul_right r w) (dvd_mul_of_dvd_right hh m)
    rw [Nat.mul_sub,show m*(q*w)=q*m*w by ring,←hm,Nat.sub_mul] at hd
    have := Nat.mul_le_mul_right w (show 2 ≤ r by omega)
    rwa [show r*w-(r*w-2*w-m*2)=2*(w+m) by
      have := Nat.mul_le_mul_left m (show 2 ≤ q*w by omega)
      rw [show m*(q*w)=q*m*w by ring,←hm,Nat.sub_mul] at this;omega] at hd
  have := Nat.le_of_dvd (by omega) hc
  omega

theorem no_mixed_other (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 e f) (he : e=0) (hf : f=0) : False := by
  have hh : r ∣ q-2 := by simpa [he,hf] using H.div
  have := Nat.le_of_dvd (by omega) hh
  omega

end Stripe
end ZeroSpacing

