import BladeAxis
namespace FourSquareRefinement.Blade

def frame (p : Spin) : Frame := ⟨2*p.a,p.b+p.c,p.b-p.c,2*p.d⟩
def row (b : Bool) (p : Spin) := grid b (frame p)
def mul (p : Spin) (k : ℤ) : Spin := ⟨k*p.a,k*p.b,k*p.c,k*p.d⟩

def raw (b : Bool) (q : Grid) : Spin :=
  if b then
    ⟨4*q.A,2*q.U+q.V+4*q.E,2*q.U+q.V-4*q.E,q.V-2*q.U⟩
  else
    ⟨2*(q.U+q.V),4*q.E+q.V-q.U+2*q.A,4*q.E-q.V+q.U-2*q.A,q.V-q.U-2*q.A⟩

lemma rowRaw (b : Bool) (q : Grid) : row b (raw b q)=times q 8 := by
  cases b <;> simp [row,grid,frame,plus,minus,raw,times] <;> ring_nf <;> simp

lemma rawRow (b : Bool) (p : Spin) : raw b (row b p)=mul p 8 := by
  cases b <;> simp [row,grid,frame,plus,minus,raw,mul] <;> ring_nf <;> simp

lemma mulTimes (b : Bool) (q : Grid) (k : ℤ) : raw b (times q k)=mul (raw b q) k := by
  cases b <;> simp [raw,times,mul] <;> ring_nf <;> simp

def On (b : Bool) (r s : ℤ) (f p : Spin) :=
  Inc f (coords (signs b) (2*r) (2*s) (row b p))

lemma onRaw {b : Bool} {f : Spin} {q : Grid} (h : Inc f (coords (signs b) 0 0 q)) :
    On b 0 0 f (raw b q) := by
  rw [On,rowRaw]
  simp only [Inc,coords,times] at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma scaleEq {b : Bool} {f p : Spin} {k : ℤ} (hk : k≠0) :
    On b 0 0 f (mul p k) ↔ On b 0 0 f p := by
  have h : row b (mul p k)=times (row b p) k := by
    cases b <;> simp [row,grid,frame,plus,minus,mul,times] <;> ring_nf <;> simp
  unfold On
  rw [h]
  simp only [Inc,coords,times]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hk
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨by linear_combination k*h1,by linear_combination k*h2,
    by linear_combination k*h3,by linear_combination k*h4⟩

end FourSquareRefinement.Blade
