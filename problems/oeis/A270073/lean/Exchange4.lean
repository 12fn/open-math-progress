import TwinCriterion4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

def exchangePoint (p : Point) : Point := ⟨p.y,p.x,-p.w,-p.z,-p.t⟩

lemma exchangeNorm (p : Point) : (exchangePoint p).N=p.N := by
  simp only [exchangePoint,Point.N]; ring

lemma exchangeSign (p : Point) : (exchangePoint p).x*(exchangePoint p).y=p.x*p.y :=
  mul_comm _ _

lemma exchangeTwice (p : Point) : exchangePoint (exchangePoint p)=p := by
  cases p; simp [exchangePoint]

def paired (f : Spin) : Prop := 2 ∣ f.b ∧ 2 ∣ f.d

lemma lowerPair (hp : f.Produces g p) (he : paired f) :
    ∃ u v : Spin, u.Produces v (exchangePoint p) ∧ 2*u.H=f.H ∧ u.K*4=f.K := by
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := he
  refine ⟨⟨b,f.a,d,f.c⟩,⟨g.b,2*g.a,g.d,2*g.c⟩,?_,?_,?_⟩
  · simp only [Produces,omegaPair,X,Y,Z,W,T,exchangePoint,hb,hd] at hp ⊢
    obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hp
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · simp only [H,hb,hd]; ring
  simp only [K,hb,hd]; ring

lemma gramExact (hp : f.Produces g p) :
    f.H*g.H-(f.dot g)^2=2*(p.x+p.y)^2+4*(p.z+p.w)^2 := by
  have hc := cone hp
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hp
  rw [gram,hx,hy,hz,hw,ht,ho]
  unfold Point.Q at hc
  linarith


end FourSquareRefinement.Spin
