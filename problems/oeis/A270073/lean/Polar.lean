import Base
namespace FourSquareRefinement.Frame

def minusDot (p u : Frame) : ℤ :=
  p.a*u.a+6*p.s*u.s-2*p.d*u.d-2*p.t*u.t

def plusDot (p u : Frame) : ℤ :=
  p.a*u.a-2*p.s*u.s+6*p.d*u.d+2*p.t*u.t

def NZ (p : Frame) := p.a ≠ 0 ∨ p.s ≠ 0 ∨ p.d ≠ 0 ∨ p.t ≠ 0

lemma minusWitness (p : Frame) {r s : ℤ} (h : p.F = 6*s^2-r^2) :
    ∃ u : Frame, u.NZ ∧ u.F = 0 ∧ p.minusDot u = 0 := by
  let w : Frame := ⟨2,0,1,1⟩
  by_cases he : p.a = p.d+p.t
  · exact ⟨w,Or.inl (by decide),by rfl,by simp only [w,minusDot]; linarith⟩
  let z : Frame := ⟨p.a-r,p.s-s,p.d-r,p.t⟩
  let u := (w.scale z.F).line (z.scale (-2*(p.minusDot w))) 1
  refine ⟨u,?_,?_,?_⟩
  · have hu : u.a - u.d - u.t = -4*(p.a-p.d-p.t)^2 := by
      simp only [u,line,scale,z,w,F,minusDot]
      ring
    have hn : p.a-p.d-p.t ≠ 0 := by omega
    have hne : -4*(p.a-p.d-p.t)^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hn)
    unfold NZ
    omega
  · have hf : w.F = 0 := rfl
    have hz : z.minusDot w = p.minusDot w := by simp only [z,w,minusDot]; ring
    have norm (x y : Frame) (a b : ℤ) :
        ((x.scale a).line (y.scale b) 1).F =
          a^2*x.F+2*a*b*y.minusDot x+b^2*y.F := by
      simp only [F,line,scale,minusDot]; ring
    rw [norm,hf,hz]
    ring
  · have hz : z.F = 2*p.minusDot z := by
      unfold F at h
      simp only [z,F,minusDot]
      linear_combination -h
    simp only [u,line,scale,minusDot] at *
    rw [hz]
    ring

lemma plusWitness (p : Frame) {r s : ℤ} (h : p.posF = r^2+6*s^2) :
    ∃ u : Frame, u.NZ ∧ u.posF = 0 ∧ p.plusDot u = 0 := by
  let w : Frame := ⟨0,1,0,1⟩
  by_cases he : p.s = p.t
  · exact ⟨w,Or.inr (Or.inl (by decide)),by rfl,by simp only [w,plusDot]; linarith⟩
  let z : Frame := ⟨p.a-r,p.s,p.d-s,p.t⟩
  let u := (w.scale z.posF).line (z.scale (-2*(p.plusDot w))) 1
  refine ⟨u,?_,?_,?_⟩
  · have hu : u.s - u.t = 4*(p.s-p.t)^2 := by
      simp only [u,line,scale,z,w,posF,plusDot]
      ring
    have hn : p.s-p.t ≠ 0 := by omega
    have hne : 4*(p.s-p.t)^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hn)
    unfold NZ
    omega
  · have hf : w.posF = 0 := rfl
    have hz : z.plusDot w = p.plusDot w := by simp only [z,w,plusDot]; ring
    have norm (x y : Frame) (a b : ℤ) :
        ((x.scale a).line (y.scale b) 1).posF =
          a^2*x.posF+2*a*b*y.plusDot x+b^2*y.posF := by
      simp only [posF,line,scale,plusDot]; ring
    rw [norm,hf,hz]
    ring
  · have hz : z.posF = 2*p.plusDot z := by
      unfold posF at h
      simp only [z,posF,plusDot]
      linear_combination -h
    simp only [u,line,scale,plusDot] at *
    rw [hz]
    ring

end FourSquareRefinement.Frame
