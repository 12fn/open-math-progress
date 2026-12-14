import CliffContract5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

lemma k_not_three (h : pair g f=1) : ¬3 ∣ f.K := by
  intro he
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := Kmod f he
  have h' : (3:ℤ) ∣ 1 := by
    refine ⟨g.a*a+g.b*b+g.c*c+g.d*d,?_⟩
    rw [← h,pair,ha,hb,hc,hd]; ring
  omega

lemma unpaired (h : pair g f=1) (he : paired f) {b d : ℤ} :
    ¬paired ⟨b,f.a,d,f.c⟩ := by
  rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := he
  change f.a=2*a at ha
  change f.c=2*c at hc
  have h' : (2:ℤ) ∣ 1 := by
    refine ⟨g.a*a+g.b*b+g.c*c+g.d*d,?_⟩
    rw [← h,pair,ha,hb,hc,hd]; ring
  omega

lemma exchange {i : Spin} (hv : f.Produces i v) {b d : ℤ}
    (hb : f.b=2*b) (hd : f.d=2*d) :
    Produces ⟨b,f.a,d,f.c⟩ ⟨i.b,2*i.a,i.d,2*i.c⟩ (exchangePoint v) := by
  simp only [Produces,omegaPair,X,Y,Z,W,T,exchangePoint,hb,hd] at hv ⊢
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hv
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end FourSquareRefinement.Clifford
