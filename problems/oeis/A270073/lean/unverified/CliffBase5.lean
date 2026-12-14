import DiscLink5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

def J (v : Point) (f : Spin) : Spin :=
  ⟨v.t*f.a-v.y*f.c-v.z*f.d,v.t*f.b-2*v.w*f.c+v.x*f.d,
   v.x*f.a+v.z*f.b-v.t*f.c,2*v.w*f.a-v.y*f.b-v.t*f.d⟩

def scale (c : ℤ) (f : Spin) : Spin := ⟨c*f.a,c*f.b,c*f.c,c*f.d⟩
def zero : Spin := ⟨0,0,0,0⟩

lemma square (v : Point) (f : Spin) :
    J v (J v f)=scale (-v.Q) f := by
  simp only [J,scale,Q,Spin.mk.injEq]
  and_intros <;> ring

lemma anti (v u : Point) (f : Spin) :
    (J v (J u f)).addMul (J u (J v f)) 1 1=scale (-v.polar u) f := by
  simp only [J,addMul,scale,polar,Spin.mk.injEq]
  and_intros <;> ring

lemma j_zero (v : Point) : J v zero=zero := by simp [J,zero]

lemma j_square (hv : v.Q=0) (f : Spin) : J v (J v f)=zero := by
  simp [square,hv,scale,zero]

lemma image (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (f : Spin) :
    J v (J v (J u f))=zero ∧ J u (J v (J u f))=zero := by
  refine ⟨j_square hv _,?_⟩
  have hh := anti v u (J u f)
  rw [j_square hu,j_zero,h] at hh
  generalize J u (J v (J u f))=x at hh ⊢
  cases x
  simpa [addMul,scale,zero] using hh

end FourSquareRefinement.Clifford
