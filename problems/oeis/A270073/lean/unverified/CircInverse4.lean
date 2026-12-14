import CircRotate4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable [Fact p.Prime]

lemma slope_param (ht : (2:ZMod p)≠0) (a : Option (ZMod p)) :
    slope p (param p a)=a := by
  cases a with
  | none => simp [param,slope,pole]
  | some t =>
    by_cases h : 1+t^2=0
    · simp [param,h,slope]
    have he : 1+(1-t^2)/(1+t^2)=2/(1+t^2) := by field_simp;ring
    have hv : (2:ZMod p)/(1+t^2)≠0 := div_ne_zero ht h
    simp only [param,dif_neg h,slope,ray,he,if_neg hv,Option.some.injEq]
    field_simp

lemma preimage (ht : (2:ZMod p)≠0) (x y : ZMod p) (he : x^2+y^2=1) (h : 1+x≠0) :
    1+(y/(1+x))^2≠0 ∧ (1-(y/(1+x))^2)/(1+(y/(1+x))^2)=x ∧
    2*(y/(1+x))/(1+(y/(1+x))^2)=y := by
  have hh : 1+(y/(1+x))^2=2/(1+x) := by field_simp;linear_combination he
  rw [hh]
  refine ⟨div_ne_zero ht h,?_,?_⟩
  · field_simp
    linear_combination -he
  field_simp

lemma param_slope (ht : (2:ZMod p)≠0) (a : Round p ⊕ Roots p) :
    param p (slope p a)=a := by
  rcases a with ⟨⟨x,y⟩,he⟩|⟨t,he⟩
  · change x^2+y^2=1 at he
    by_cases h : 1+x=0
    · have hx : x= -1 := by linear_combination h
      subst x
      have hy : y^2=0 := by linear_combination he
      have hy' := sq_eq_zero_iff.mp hy
      subst y
      simp [param,slope,pole]
    obtain ⟨h₁,h₂,h₃⟩ := preimage ht x y he h
    simp only [slope,if_neg h,param,dif_neg h₁]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext h₂ h₃))
  have h : 1+t^2=0 := by rw [he,add_neg_cancel]
  simp [slope,param,h]

def project (ht : (2:ZMod p)≠0) (a : Pairs p) : Option (ZMod p) ≃ Label p :=
  (Equiv.mk (param p) (slope p) (slope_param ht) (param_slope ht)).trans
    (Equiv.sumCongr (rotate a) (Equiv.refl (Roots p)))


end FourSquareRefinement.Circle
