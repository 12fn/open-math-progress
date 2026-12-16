import Smaller5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

def pureTest (n : ℕ) :=
  ∃ (f : Spin) (M x y : ℤ), M ∣ pivot f ∧ pivot f≠0 ∧ n*|pivot f|<f.c^2 ∧
    allowed (A f) (C f) M.natAbs ∧ A f*x^2+2*B f*x*y+C f*y^2=4*M^2*n

theorem pureTest.good (h : pureTest n) : Good n := by
  obtain ⟨f,M,x,y,⟨d,hd⟩,hm,hw,ha,he⟩ := h
  rw [mul_comm] at hd
  rw [← form] at he
  exact (fits_smaller hd hm hw ha he).good

theorem necessary (hn : v.N=n) (hs : Squarefree n)
    (hq : v.Q=0) (hx : 0≤v.x*v.y) (hnq : ¬IsSquare (v.x*v.y)) :
    pureTest n := by
  have hx' : 0<v.x*v.y := lt_of_le_of_ne hx (fun h => hnq ⟨0,by rw [← h,mul_zero]⟩)
  have hz : v.z≠0 := by
    intro h
    apply hnq
    refine ⟨v.t,?_⟩
    unfold Q at hq
    rw [h] at hq
    linarith
  obtain ⟨d,x,y,i,j,h₁,h₂,h₃⟩ := splitPair v.x v.y
  obtain ⟨f,hf,hw,ha⟩ := choose_wide hn hs h₃ hq hx' hz
  have hm := pivot_ne hnq hf
  obtain ⟨D,M,e,u,t,hM,hd,he⟩ := splitPair (pivot f) d
  refine ⟨f,M,e*x,e*y,⟨D,hM.trans (mul_comm _ _)⟩,hm,hw,
    smaller_allowed hf hm h₁ h₂ hM hd he ha,?_⟩
  rw [← form,← cancel_cost hM hm,← mul_assoc,← mul_assoc D e,← hd,← h₁,← h₂]
  exact (fits_of hf hm hx hn).value

theorem pure_iff (hn : n%8=7) (hs : Squarefree n) :
    Good n ↔ pureTest n := by
  refine ⟨fun h => ?_,pureTest.good⟩
  obtain ⟨v,hq,hx,he⟩ := pointOfGood h
  exact necessary he hs hq hx (not_square (by omega) hq)

end FourSquareRefinement.Avoid
