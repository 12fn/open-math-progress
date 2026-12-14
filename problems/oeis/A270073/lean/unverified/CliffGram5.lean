import CliffBase5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

lemma lagrange (v u : Point) :
    v.delta u=(v.x*u.y-v.y*u.x)^2+(v.x*u.z-v.z*u.x)^2+(v.x*u.w-v.w*u.x)^2+
      (v.y*u.z-v.z*u.y)^2+(v.y*u.w-v.w*u.y)^2+(v.z*u.w-v.w*u.z)^2 := by
  unfold delta N Point.dot
  ring

lemma nontrivial (hd : 0<v.delta u) : ∃ f : Spin, J v (J u f)≠zero := by
  by_contra! e
  have a := e ⟨1,0,0,0⟩
  have b := e ⟨0,1,0,0⟩
  have c := e ⟨0,0,1,0⟩
  have d := e ⟨0,0,0,1⟩
  simp [J,zero] at a b c d
  have xy : v.x*u.y-v.y*u.x=0 := by linarith only [a.1,c.2.2.1]
  have xz : v.x*u.z-v.z*u.x=0 := by linarith only [d.2.2.1]
  have xw : v.x*u.w-v.w*u.x=0 := by linarith only [a.2.1]
  have yz : v.y*u.z-v.z*u.y=0 := by linarith only [b.1]
  have yw : v.y*u.w-v.w*u.y=0 := by linarith only [c.2.2.2]
  have zw : v.z*u.w-v.w*u.z=0 := by linarith only [b.2.1,c.2.2.1]
  rw [lagrange,xy,xz,xw,yz,yw,zw] at hd
  norm_num at hd

end FourSquareRefinement.Clifford
