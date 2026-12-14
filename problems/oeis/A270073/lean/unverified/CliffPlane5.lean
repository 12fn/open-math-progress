import CliffExchange5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

def Holds (f : Spin) (v u : Point) :=
  (f.Contains v ∧ f.Contains u) ∨ (f.Contains (exchangePoint v) ∧ f.Contains (exchangePoint u))

lemma normalize {i j : Spin} (hv : f.Produces i v) (hu : f.Produces j u)
    (h : pair g f=1) :
    ∃ a t : Spin, pair t a=1 ∧ ¬paired a ∧ Holds a v u := by
  by_cases he : paired f
  · obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := he
    refine ⟨⟨b,f.a,d,f.c⟩,⟨2*g.b,g.a,2*g.d,g.c⟩,?_,unpaired h ⟨⟨b,hb⟩,⟨d,hd⟩⟩,
      .inr ⟨⟨_,exchange hv hb hd⟩,⟨_,exchange hu hb hd⟩⟩⟩
    simp only [pair,hb,hd] at h ⊢
    linarith
  exact ⟨f,g,h,he,.inl ⟨⟨_,hv⟩,⟨_,hu⟩⟩⟩

lemma extract (ho : ¬paired f) (hv : f.Contains v) (hu : f.Contains u) :
    ∃ e : ℤ, v.delta u=f.K*e^2 := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hu
  have he : 4*v.delta u=f.K*(i.omegaPair j)^2 := producingDet hi hj
  have hd : 2 ∣ i.omegaPair j := by
    by_contra h
    have hh := powers (i.omegaPair j)
    obtain ⟨a,ha⟩ : (4:ℤ) ∣ (i.omegaPair j)^2-1 := by omega
    apply notFour ho
    exact ⟨v.delta u-f.K*a,by linear_combination -f.K*ha-he⟩
  obtain ⟨e,he'⟩ := hd
  rw [he'] at he
  exact ⟨e,by linarith⟩

end FourSquareRefinement.Clifford
