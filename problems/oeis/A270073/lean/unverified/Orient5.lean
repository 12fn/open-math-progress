import Tangent5
namespace FourSquareRefinement.SplitConic
open ModLift
variable {p : ℕ} [Fact p.Prime] {x y z w t : ℤ} {r s a h : ZMod p}

lemma swap_data (d : Data p r s x y z w t) : Data p (-r) s y x w z t := by
  refine ⟨by rw [neg_sq]; exact d.circle,?_,?_,?_,?_,?_,?_⟩
  · rw [d.second]; ring
  · rw [d.first]; ring
  · rw [d.root,binary,binary]; ring
  · rw [add_comm]; exact d.front
  · rw [mul_comm]; exact d.sign
  rw [mul_comm y x]; exact d.parity

lemma no_minus (h₃ : p%4=3) : ¬IsSquare (-1:ZMod p) := by
  intro h
  exact ZMod.exists_sq_eq_neg_one_iff.mp h h₃

lemma rotate_choice (h₃ : p%4=3) :
    (∃ a : ZMod p, a^2=2*r*s) ∨ (∃ a : ZMod p, a^2=2*(-r)*s) := by
  rcases sqSign (no_minus h₃) (2*r*s) with ⟨a,ha⟩|⟨a,ha⟩
  · exact .inl ⟨a,by rw [sq,ha]⟩
  exact .inr ⟨a,by rw [sq,← ha]; ring⟩

lemma nonzero (h₃ : p%4=3) (hc : r^2+s^2= -1) (ha : a^2=2*r*s) : a≠0 := by
  have hn := no_minus h₃
  have h₂ := Circle.two_ne (Fact.out : p.Prime) (by omega)
  intro e
  rw [e,zero_pow (by decide)] at ha
  rcases mul_eq_zero.mp ha.symm with hr|hs
  · have := (mul_eq_zero.mp hr).resolve_left h₂
    simp [this] at hc
    exact hn ⟨s,by rw [← sq,hc]⟩
  simp [hs] at hc
  exact hn ⟨r,by rw [← sq,hc]⟩

end FourSquareRefinement.SplitConic
