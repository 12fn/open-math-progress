import LiftBack4
namespace FourSquareRefinement.ModLift
variable {p : ℕ} {x y z w t : ℤ} {r s : ZMod p}

theorem exact_iff (hp : p.Prime) (h₃ : p%4=3) :
    Good p ↔ ∃ (r s : ZMod p) (x y z w t : ℤ), Data p r s x y z w t ∧
      x^2+y^2+z^2+w^2<2*p ∧ t^2<p := by
  constructor
  · intro hg
    obtain ⟨q,hq,hxy,t,ht⟩ := Rotor.from_good hg
    rw [Quaternion.normSq_def'] at hq
    rw [← sq] at ht
    obtain ⟨r,s,h⟩ := exists_data hp h₃ hq.symm hxy ht
    exact ⟨r,s,_,_,_,_,t,h,by omega,by rw [← ht]; exact (bounds h.front hq.symm).2⟩
  rintro ⟨r,s,x,y,z,w,t,h,hn,ht⟩
  exact good (by omega) h hn ht

theorem small_box (ho : p%2=1) (h : Data p r s x y z w t)
    (hx : 2*x^2<p) (hy : 2*y^2<p) (hz : 2*z^2<p) (hw : 2*w^2<p) (ht : t^2<p) :
    Good p := good ho h (by omega) ht

end FourSquareRefinement.ModLift
