
namespace A126326Powers
open A126326Squares (State scale baseStep tail tailSeed)
def block7 (v : State ℤ) : State ℤ := ((-7847785)*v.1+(13152656)*v.2.1+(12109627)*v.2.2,(-24219254)*v.1+(40590723)*v.2.1+(37371910)*v.2.2,(-74743820)*v.1+(125268386)*v.2.1+(115334543)*v.2.2)

theorem d_seven (v : State ℤ) : dStep^[7] v = block7 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block7]
  ring_nf
  simp

theorem base_twentyone (v : State ℤ) : baseStep^[21] v = scale 128 (block7 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 7 v
  simpa [d_seven] using h

theorem block7_scale (a : ℤ) (v : State ℤ) : block7 (scale a v) = scale a (block7 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block7,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem observe7 : Function.Semiconj (observe block7) block7 (step coeff7) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block7,step,coeff7,Prod.mk.injEq]
  ring_nf
  simp

theorem tail_blocks7 (r k : ℕ) :
    tail (r+42*k) = 128^k*value coeff7 (observe block7 (tailSeed r)) k := by
  unfold tail
  rw [show (r+42*k)%2=r%2 by omega,show (r+42*k)/2=21*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block7 coeff7 21 128 base_twentyone block7_scale observe7]
  rfl

end A126326Powers
