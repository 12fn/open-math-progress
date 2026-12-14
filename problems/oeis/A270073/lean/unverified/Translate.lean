import Prim
namespace FourSquareRefinement.Frame

lemma startBits {r s : ℤ} (hc : IsCoprime r (6*s)) (k : ℤ) :
    ∃ b i j : ℤ, (b=0 ∨ b=1) ∧ k=b+2*i*r+12*j*s := by
  obtain ⟨u,v,h⟩ := hc
  let q := k / 2
  refine ⟨k%2,q*u,q*v,by omega,?_⟩
  have hq : k=k%2+2*q := by unfold q; omega
  linear_combination hq - 2*q*h

lemma plusTranslate {r s : ℤ} (hc : IsCoprime r (6*s)) (k : ℤ) :
    ∃ b : ℤ, ∃ w : List Change, (b=0 ∨ b=1) ∧
      (posStart (2*r) (2*s) b).walk w = posStart (2*r) (2*s) k := by
  obtain ⟨b,i,j,hb,he⟩ := startBits hc k
  refine ⟨b,[.negT,.shear i,.drift j,.negT],hb,?_⟩
  rw [he]
  simp only [posStart,walk,change]
  congr 1 <;> ring

def boost (p : Frame) (g h : ℤ) : Frame :=
  let R := p.d - p.t
  let H := g*R-3*h*p.s
  ⟨p.a,(2*g+1)*p.s-h*R,p.d+H,p.t-H⟩

def slide (p : Frame) (i j : ℤ) : Frame :=
  let U := p.a-p.d-p.t
  let H := i*(p.d-p.t)-6*j*p.s+(i^2-6*j^2)*U
  ⟨p.a+2*H,p.s+2*j*U,p.d+H+i*U,p.t+H-i*U⟩

lemma boostF (p : Frame) {g h : ℤ} (he : (2*g+1)^2-6*h^2=1) :
    (p.boost g h).F = p.F := by
  simp only [F,boost]
  linear_combination (6*p.s^2-(p.d-p.t)^2)*he

lemma slideF (p : Frame) (i j : ℤ) : (p.slide i j).F=p.F := by
  simp only [F,slide]
  ring

lemma boostStart (r s k g h : ℤ) :
    (negStart (2*r) (2*s) k).boost g h =
      negStart (2*((2*g+1)*r-6*h*s)) (2*((2*g+1)*s-h*r)) (k+r-((2*g+1)*r-6*h*s)) := by
  simp only [negStart,boost]
  congr 1 <;> ring

lemma slideStart (r s k i j : ℤ) :
    (negStart (2*r) (2*s) k).slide i j =
      negStart (2*r) (2*s) (k+2*i*r-12*j*s) := by
  simp only [negStart,slide]
  congr 1 <;> ring

lemma minusTranslate {r s : ℤ} (hc : IsCoprime r (6*s)) (k : ℤ) :
    ∃ b i j : ℤ, (b=0 ∨ b=1) ∧
      (negStart (2*r) (2*s) b).slide i j = negStart (2*r) (2*s) k := by
  obtain ⟨b,i,j,hb,he⟩ := startBits hc k
  refine ⟨b,i,-j,hb,?_⟩
  rw [slideStart,he]
  ring_nf

end FourSquareRefinement.Frame
