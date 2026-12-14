import Directions
namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]

lemma shortDirection (v : ZMod p) : ∃ x y : ℤ, 0<x^2+y^2 ∧ x^2+y^2<2*p ∧
    (x:ZMod p)=v*y ∧ (y:ZMod p)≠0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp' : (2:ℤ)≤p := by omega
  obtain ⟨a,b,m,hm,hb,he⟩ := shortForm (D:=(p:ℤ)^2) (by positivity) ((p:ℤ)^2)
      (p*v.val) ((v.val:ℤ)^2+1) (by positivity) (by ring)
  let x := (p:ℤ)*a+v.val*b
  have he' : m=x^2+b^2 := by unfold x; linear_combination he
  have hl : m<2*p := by nlinarith
  have hv : (x:ZMod p)=v*b := by simp [x]
  refine ⟨x,b,by rwa [← he'],by rwa [← he'],hv,?_⟩
  intro h
  have hx : (x:ZMod p)=0 := by rw [hv,h,mul_zero]
  obtain ⟨X,hX⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  obtain ⟨Y,hY⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h
  have hd : (p:ℤ)^2 ∣ m := ⟨X^2+Y^2,by rw [he',hX,hY]; ring⟩
  nlinarith [Int.le_of_dvd hm hd]

lemma smallDir {v : ZMod p} (h : v ∈ bad p) : ∃ x y : ℤ, x^2+y^2<2*p ∧
    (x:ZMod p)=v*y ∧ (y:ZMod p)≠0 ∧ ¬IsSquare ((x^2+y^2:ℤ):ZMod p) := by
  obtain ⟨x,y,_,hl,hx,hy⟩ := shortDirection v
  refine ⟨x,y,hl,hx,hy,?_⟩
  rintro ⟨z,hz⟩
  apply (Finset.mem_filter.mp h).2
  refine ⟨z/y,?_⟩
  push_cast at hz
  rw [hx] at hz
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination hz

end FourSquareRefinement.Sieve
