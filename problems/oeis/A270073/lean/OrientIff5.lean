import Orient5
namespace FourSquareRefinement.SplitConic
open ModLift
variable {p : ℕ} [Fact p.Prime] {x y z w t : ℤ} {r s a h : ZMod p}

def coef (r s : ZMod p) := 1+2*(s^2-r^2)

lemma root_iff (h₃ : p%4=3) (hc : r^2+s^2= -1) (ha : a^2=2*r*s)
    (x y t : ZMod p) :
    t^2=binary r s x y ↔ ∃ h : ZMod p,
      y=slope a (coef r s) h*x ∧ t^2=(height a (coef r s) h*x)^2 := by
  have h₂ := Circle.two_ne (Fact.out : p.Prime) (by omega)
  have he := nonzero h₃ hc ha
  have hd (h : ZMod p) : h^2+a^2≠0 := fun e => he (Circle.anis h₃ e).2
  rw [← tangent_param h₂ he hd,quad,ha]
  rfl

def short (p : ℕ) (x y z w t : ℤ) :=
  x^2+y^2+z^2+w^2<2*p ∧ t^2<p

lemma oriented_iff (h₃ : p%4=3) :
    Good p ↔ ∃ (r s a : ZMod p) (x y z w t : ℤ), a^2=2*r*s ∧
      Data p r s x y z w t ∧ short p x y z w t := by
  rw [exact_iff Fact.out h₃]
  constructor
  · rintro ⟨r,s,x,y,z,w,t,d,h₁,h₂⟩
    rcases rotate_choice (r:=r) (s:=s) h₃ with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨r,s,a,x,y,z,w,t,ha,d,h₁,h₂⟩
    exact ⟨-r,s,a,y,x,w,z,t,ha,swap_data d,by linarith,h₂⟩
  rintro ⟨r,s,a,x,y,z,w,t,_,d,h⟩
  exact ⟨r,s,x,y,z,w,t,d,h⟩

end FourSquareRefinement.SplitConic
