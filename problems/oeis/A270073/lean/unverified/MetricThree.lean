import GramForms
namespace FourSquareRefinement.Blade

variable {b : Bool} {d f : Spin}

lemma squareObstruction (hd : metric b d d=0) (hp : Primitive d) :
    ¬IsSquare (2*lengthD d) := by
  rintro ⟨x,hx⟩
  unfold lengthD at hx
  have h := congrArg (fun z : ℤ => (z:ZMod 3)) hx
  push_cast at h
  have ht : ∀ a c t k : ZMod 3, 2*(3*a*c-2*t^2)=k*k → t=0 ∧ k=0 := by decide +kernel
  obtain ⟨ht,hk⟩ := ht _ _ _ _ h
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d.d 3).mp ht
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hk
  norm_num at hi hj
  rw [hi,hj] at hx
  have hbc : (3:ℤ) ∣ 2*d.b*d.c := by
    exact ⟨j^2+4*i^2,by linarith⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*d.b*d.c) 3).mpr (by simpa using hbc)
  unfold metric at hd
  have hd' := congrArg (fun z : ℤ => (z:ZMod 3)) hd
  push_cast at he hd'
  rw [ht] at hd'
  have hl : ∀ a x y z : ZMod 3, 2*x*y=0 →
      a*a+x*x+y*y-2*z*(x*y+y*x)+2*z*0*0=0 → a=0 ∧ x=0 ∧ y=0 := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := hl _ _ _ _ he hd'
  exact noCommon hp (by decide : Nat.Prime 3)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht)

end FourSquareRefinement.Blade
