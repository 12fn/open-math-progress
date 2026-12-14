import HalfMate
namespace FourSquareRefinement.Spin

lemma halfDirections {v : Point} (hq : v.Q=0) (hn : 0<v.N) :
    ∃ f g : Spin, g.Produces f v ∧ f.H^2 ≤ 11*v.N ∧ f.H*g.H ≤ 11*v.N ∧
      (f.addMul g 1 1).H ≤ g.H+2*f.H := by
  obtain ⟨f,g,h,hp,hh,_⟩ := reduced hq hn
  obtain ⟨k,hk,hk'⟩ := center f.H (f.dot g) hp
  refine ⟨f,_,changeBasis h k,by omega,?_,?_⟩
  · have hem : (2*(f.dot g-f.H*k))^2 ≤ f.H^2 :=
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
    rw [heightFormula]
    linarith [gramBound h]
  · have ht : (f.addMul (f.addMul g k (-1)) 1 1).H =
        (f.addMul g k (-1)).H + f.H + 2*(f.H*k - f.dot g) := by
      simp only [addMul,H,dot]; ring
    linarith

lemma halfBound {v : Point} {f g : Spin} (hv : g.Produces f v)
    (hn : 0<v.N) (hf : f.H^2 ≤ 11*v.N) (hfg : f.H*g.H ≤ 11*v.N)
    (hs : (f.addMul g 1 1).H ≤ g.H+2*f.H) (hl : v.N ≤ 3*f.K) :
    g.K ≤ 1000*v.N ∧ (f.addMul g 1 1).K ≤ 1000*v.N := by
  have h₁ : 8*v.N ≤ 27*f.H^2 := by linarith [Kbound f]
  have h₂ : (f.H*g.H)^2 ≤ (11*v.N)^2 := by
    have := Hpos hv hn
    have := Hpos (negative hv) hn
    gcongr
  have hg : g.H^2 ≤ 410*v.N := by
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg g.H),sq_nonneg v.N]
  have ht : (f.addMul g 1 1).H^2 ≤ (g.H+2*f.H)^2 := by
    have : 0 ≤ (f.addMul g 1 1).H := by unfold H; positivity
    gcongr
  constructor <;> linarith [Kbound g,Kbound (f.addMul g 1 1)]

end FourSquareRefinement.Spin
