import Exterior
namespace FourSquareRefinement.Spin

lemma gram (f g : Spin) :
    f.H*g.H-(f.dot g)^2 = 2*(f.X g)^2+2*(f.Y g)^2+4*(f.Z g)^2+(f.W g)^2+
      2*(f.T g)^2+2*(f.omegaPair g-f.T g)^2 := by
  simp only [H,dot,X,Y,Z,W,T,omegaPair]
  ring

lemma gramBound {f g : Spin} {p : Point} (h : f.Produces g p) :
    f.H*g.H-(f.dot g)^2 ≤ 8*p.N := by
  have hc := cone h
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  rw [gram,hx,hy,hz,hw,ht,ho]
  unfold Point.Q at hc
  unfold Point.N
  nlinarith [sq_nonneg (p.x-p.y),sq_nonneg (p.z-p.w),sq_nonneg p.x,sq_nonneg p.y]

lemma Hpos {f g : Spin} {p : Point} (h : f.Produces g p) (hn : 0 < p.N) : 0 < f.H := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  have he := gram f g
  rw [ho,hx,hy,hz,hw,ht] at he
  have hp : 0 < f.H*g.H := by
    unfold Point.N at hn
    nlinarith [sq_nonneg p.t,sq_nonneg (f.dot g),sq_nonneg p.z,sq_nonneg p.w]
  exact pos_of_mul_pos_left hp (by unfold H; positivity)

lemma changeBasis {f g : Spin} {p : Point} (h : f.Produces g p) (k : ℤ) :
    (f.addMul g k (-1)).Produces f p := by
  simp only [Produces,omegaPair,X,Y,Z,W,T,addMul] at *
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination ho
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz
  · linear_combination hw
  · linear_combination ht

lemma heightFormula (f g : Spin) (k : ℤ) :
    f.H*(f.addMul g k (-1)).H =
      (f.dot g-f.H*k)^2+f.H*g.H-(f.dot g)^2 := by
  simp only [H,dot,addMul]
  ring

lemma reduced {p : Point} (hq : p.Q=0) (hn : 0 < p.N) :
    ∃ f g : Spin, f.Produces g p ∧ 0 < f.H ∧ 3*f.H^2 ≤ 32*p.N ∧
      ∀ x y : Spin, x.Produces y p → f.H ≤ x.H := by
  classical
  have ex : ∃ m : ℕ, ∃ f g : Spin, f.Produces g p ∧ f.H=m := by
    obtain ⟨f,g,h⟩ := decompose p hq
    exact ⟨f.H.toNat,f,g,h,(Int.toNat_of_nonneg (Hpos h hn).le).symm⟩
  obtain ⟨f,g,h,hf⟩ := Nat.find_spec ex
  have hp := Hpos h hn
  obtain ⟨k,hk,hk'⟩ := center f.H (f.dot g) hp
  let v := f.addMul g k (-1)
  have hv : v.Produces f p := changeBasis h k
  have hh : v.H = (v.H.toNat:ℤ) := (Int.toNat_of_nonneg (Hpos hv hn).le).symm
  have hm : f.H ≤ v.H := by
    rw [hf,hh]
    exact_mod_cast Nat.find_min' ex (show ∃ x y : Spin, x.Produces y p ∧
      x.H=(v.H.toNat:ℤ) from ⟨v,f,hv,hh⟩)
  have hg := heightFormula f g k
  change f.H*v.H = _ at hg
  refine ⟨f,g,h,hp,?_,?_⟩
  · nlinarith [gramBound h,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
  intro x y hxy
  have h₁ : x.H = (x.H.toNat:ℤ) := (Int.toNat_of_nonneg (Hpos hxy hn).le).symm
  rw [hf,h₁]
  exact_mod_cast Nat.find_min' ex (show ∃ a b : Spin, a.Produces b p ∧
    a.H=(x.H.toNat:ℤ) from ⟨x,y,hxy,h₁⟩)

end FourSquareRefinement.Spin
