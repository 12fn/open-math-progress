import LiftGood4
namespace FourSquareRefinement.ModLift
open Quaternion
variable {p : ℕ} {x y z w t : ℤ} {r s : ZMod p}

lemma exists_data (hp : p.Prime) (h₃ : p%4=3)
    (hn : (p:ℤ)=x^2+y^2+z^2+w^2) (hxy : 0≤x*y) (he : x*y+2*z*w=t^2) :
    ∃ r s : ZMod p, Data p r s x y z w t := by
  have : Fact p.Prime := ⟨hp⟩
  let q : ℍ[ℤ] := ⟨x,y,z,w⟩
  have hnq : Quaternion.normSq q=p := by rw [Quaternion.normSq_def']; exact hn.symm
  have hz := Circle.nonzero hp.squarefree hp hnq
  have hm := Rotor.mod_null (a:=q) (p:=p) (by rw [hnq])
  have hh : (x:ZMod p)^2+(y:ZMod p)^2≠0 := Circle.basic_axis h₃ hz hm
  rw [Quaternion.normSq_def'] at hm
  obtain ⟨r,s,h,_,_,a,b⟩ := Circle.solve (x:=(x:ZMod p)) (y:=(y:ZMod p))
    (z:=(z:ZMod p)) (u:=(w:ZMod p)) hm hh
  have hf : (z:ZMod p)=r*x+s*y := by linear_combination -a
  have hg : (w:ZMod p)=s*x-r*y := by linear_combination -b
  refine ⟨r,s,h,hf,hg,?_,?_,hxy,?_⟩
  · have hu := congrArg (fun a : ℤ => (a:ZMod p)) he
    push_cast at hu
    rw [← hu,hf,hg,binary]
    ring
  · by_contra! hc
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    simp [hx,hy] at hh
  exact ⟨z*w,by linarith⟩

end FourSquareRefinement.ModLift
