import QDescend4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]
lemma root_form (ha : (a:ZMod p)≠0) (h : IsSquare ((b:ZMod p)^2-a*c)) :
    ∃ r : ZMod p, (a:ZMod p)*r^2+2*b*r+c=0 := by
  obtain ⟨s,hs⟩ := h
  refine ⟨(s-b)/a,?_⟩
  field_simp
  linear_combination -hs

lemma small_form (ha : 0<a) (ha' : a<p) (hD : 0<d) (hd : a*c=d+b^2)
    (hs : IsSquare (-(d:ZMod p))) :
    ∃ u v m : ℤ, 0< m ∧ 3*m^2≤4*d ∧
       (p:ℤ)*m=a*u^2+2*b*u*v+c*v^2 := by
  have hp := (Fact.out : p.Prime).pos
  have h₁ : (a:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (not_le.mpr ha') (Int.le_of_dvd ha h)
  have h₂ : (b:ZMod p)^2-a*c= -(d:ZMod p) := by
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) hd
    push_cast at ht
    linear_combination -ht
  obtain ⟨r,hr⟩ := root_form (b:=b) (c:=c) h₁ (h₂.symm ▸ hs)
  have hc : (p:ℤ) ∣ a*(r.val:ℤ)^2+2*b*r.val+c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using hr
  obtain ⟨k,hk⟩ := hc
  have hh : (a*p)*k=d+(a*r.val+b)^2 := by linear_combination hd-a*hk
  obtain ⟨u,v,m,hm,hm',he⟩ := shortForm hD _ _ _ (by positivity : 0<a*p) hh
  refine ⟨p*u+r.val*v,v,m,hm,hm',?_⟩
  rw [he]
  linear_combination -v^2*hk


end FourSquareRefinement.QuarticEdge
