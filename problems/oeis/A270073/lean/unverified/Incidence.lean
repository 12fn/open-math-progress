import Minors
namespace FourSquareRefinement.Spin

lemma ofEven {f g : Spin} (ho : f.omegaPair g=0) (he : 2 ∣ f.W g) :
    ∃ p : Point, f.Produces g p := by
  obtain ⟨w,hw⟩ := he
  exact ⟨⟨f.X g,f.Y g,f.Z g,w,f.T g⟩,ho,rfl,rfl,rfl,hw,rfl⟩

lemma wedgeGram (p q : Point) :
    4*(p.N*q.N-(p.dot q)^2) =
      4*(p.x*q.y-q.x*p.y)^2+4*(p.x*q.z-q.x*p.z)^2+
      (p.x*(2*q.w)-q.x*(2*p.w))^2+4*(p.y*q.z-q.y*p.z)^2+
      (p.y*(2*q.w)-q.y*(2*p.w))^2+(p.z*(2*q.w)-q.z*(2*p.w))^2 := by
  simp only [Point.N,Point.dot]; ring

lemma producingDet {f h j : Spin} {p q : Point} (hp : f.Produces h p)
    (hq : f.Produces j q) :
    4*(p.N*q.N-(p.dot q)^2) = f.K*(h.omegaPair j)^2 := by
  obtain ⟨he,hx,hy,hz,hw,_⟩ := hp
  obtain ⟨je,jx,jy,jz,jw,_⟩ := hq
  rw [wedgeGram,← hx,← jx,← hy,← jy,← hz,← jz,← hw,← jw,
    minorXY he je,minorXZ he je,minorXW he je,minorYZ he je,minorYW he je,minorZW he je]
  unfold K
  ring

def Contains (f : Spin) (p : Point) := ∃ g : Spin, f.Produces g p

lemma initialBasis (f : Spin) :
    ∃ p q : Point, f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=f.K := by
  obtain ⟨h,j,hh,hj,hp,h₁,h₂⟩ := dualEven f
  obtain ⟨p,he⟩ := ofEven hh h₁
  obtain ⟨q,je⟩ := ofEven hj h₂
  have hd := producingDet he je
  rw [hp] at hd
  exact ⟨p,q,⟨h,he⟩,⟨j,je⟩,by linarith⟩

lemma combine {f : Spin} {p q : Point} (hp : f.Contains p) (hq : f.Contains q)
    (a b : ℤ) : f.Contains (p.comb q a b) := by
  obtain ⟨h,ho,hx,hy,hz,hw,ht⟩ := hp
  obtain ⟨j,jo,jx,jy,jz,jw,jt⟩ := hq
  refine ⟨h.addMul j a b,?_⟩
  simp only [Produces,omegaPair,X,Y,Z,W,T,Point.comb,addMul] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination a*ho+b*jo
  · linear_combination a*hx+b*jx
  · linear_combination a*hy+b*jy
  · linear_combination a*hz+b*jz
  · linear_combination a*hw+b*jw
  · linear_combination a*ht+b*jt

lemma copolar {f : Spin} {p q : Point} (hp : f.Contains p) (hq : f.Contains q) :
    p.polar q=0 := by
  have hc := cone (combine hp hq 1 1).choose_spec
  have he := cone hp.choose_spec
  have hd := cone hq.choose_spec
  simp only [Point.comb,Point.Q,Point.polar] at *
  linear_combination hc-he-hd

end FourSquareRefinement.Spin
