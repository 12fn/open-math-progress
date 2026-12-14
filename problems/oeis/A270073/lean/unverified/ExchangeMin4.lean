import Exchange4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

def low (f : Spin) (p : Point) :=
  ∀ u v : Spin, u.Produces v p ∨ u.Produces v (exchangePoint p) → f.H≤u.H

lemma lowPair (hq : p.Q=0) (hn : 0<p.N) :
    ∃ q : Point, (q=p ∨ q=exchangePoint p) ∧ ∃ f g, f.Produces g q ∧ low f q := by
  have hq' : (exchangePoint p).Q=0 := by
    simp only [Point.Q,exchangePoint] at hq ⊢
    linarith
  obtain ⟨f,g,h,_,_,hm⟩ := reduced hq hn
  obtain ⟨u,v,h',_,_,hm'⟩ := reduced hq' (by rwa [exchangeNorm])
  rcases le_total f.H u.H with hl|hl
  · refine ⟨p,.inl rfl,f,g,h,?_⟩
    rintro x y (hx|hx)
    · exact hm x y hx
    exact hl.trans (hm' x y hx)
  refine ⟨exchangePoint p,.inr rfl,u,v,h',?_⟩
  rintro x y (hx|hx)
  · exact hm' x y hx
  rw [exchangeTwice] at hx
  exact hl.trans (hm x y hx)

lemma low.even {u v : Spin} (hl : low f p) (hu : u.Produces v p) (he : paired u) :
    2*f.H ≤ u.H := by
  obtain ⟨u',v',hh,hv,_⟩ := lowerPair hu he
  linarith [hl u' v' (.inr hh)]

lemma low.odd (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) : ¬ paired f := by
  intro he
  linarith [hl.even hp he,Hpos hp hn]

lemma low.three (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) : ¬3 ∣ f.K := by
  intro h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := Kmod f h
  let v := Spin.mk a b c d
  have he : v.Produces (g.addMul g 3 0) p := by
    simp only [Produces,v,omegaPair,X,Y,Z,W,T,addMul,ha,hb,hc,hd] at hp ⊢
    obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hp
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hv : f.H=9*v.H := by simp only [H,v,ha,hb,hc,hd]; ring
  linarith [hl _ _ (.inl he),Hpos hp hn]


end FourSquareRefinement.Spin
