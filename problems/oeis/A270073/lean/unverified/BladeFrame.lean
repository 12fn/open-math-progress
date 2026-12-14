import BladeLinear
namespace FourSquareRefinement.Blade
open FourSquareRefinement.Frame

def plus (p : Frame) : Grid := ⟨p.a,p.d,p.s-p.t,2*(p.s+p.t)⟩
def minus (p : Frame) : Grid := ⟨p.d-p.t,p.s,p.a-p.d-p.t,p.a+p.d+p.t⟩

variable {n : ℕ} {r s : ℤ} {p : Frame}

lemma plusRel (hn : (n:ℤ)=r^2+6*s^2) :
    rel (coords 6 (2*r) (2*s) (plus p))=0 ↔ p.posF=4*(n:ℤ) := by
  rw [coordsRel]
  simp only [plus,posF,hn]
  constructor <;> intro h <;> linarith

lemma minusRel (hn : (n:ℤ)=6*s^2-r^2) :
    rel (coords (-6) (2*r) (2*s) (minus p))=0 ↔ p.F=4*(n:ℤ) := by
  rw [coordsRel]
  simp only [minus,F,hn]
  constructor <;> intro h <;> linarith

lemma readyCost {b : Bool} (hr : Ready n p b) : p.a^2+4*p.s^2+4*p.d^2 ≤ 8*(n:ℤ) := by
  obtain ⟨a,t,z,w,l,_,_,_,_,h,_⟩ := hr
  unfold C at h
  nlinarith

lemma plusArea (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2)
    (hp : p.posF=4*(n:ℤ)) (hr : Ready n p true) :
    0 < area (coords 6 (2*r) (2*s) (plus p)) ∧
      area (coords 6 (2*r) (2*s) (plus p)) ≤ 336*(n:ℤ) := by
  have hcost := readyCost hr
  rw [coordsArea (by decide)]
  simp only [plus]
  unfold posF at hp
  constructor
  · have : (0:ℤ)<n := by omega
    nlinarith only [hn,this,sq_nonneg (p.s-p.t),sq_nonneg (p.s+p.t),sq_nonneg p.a,
      sq_nonneg p.d]
  nlinarith only [hcost,hp,hn,sq_nonneg (p.s-p.t),sq_nonneg p.a,sq_nonneg p.d]

lemma minusArea (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2)
    (hb : r^2 ≤ 4*s^2) (hp : p.F=4*(n:ℤ)) (hr : Ready n p false) :
    0 < area (coords (-6) (2*r) (2*s) (minus p)) ∧
      area (coords (-6) (2*r) (2*s) (minus p)) ≤ 576*(n:ℤ) := by
  have hcost := readyCost hr
  rw [coordsArea (by decide)]
  simp only [minus]
  unfold F at hp
  constructor
  · have : (0:ℤ)<n := by omega
    nlinarith only [hn,this,sq_nonneg (p.a-p.d-p.t),sq_nonneg (p.a+p.d+p.t),
      sq_nonneg (p.d-p.t),sq_nonneg p.s,sq_nonneg r]
  nlinarith only [hcost,hp,hn,hb,sq_nonneg p.a,sq_nonneg p.s,sq_nonneg p.d]

end FourSquareRefinement.Blade
