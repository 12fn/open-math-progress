import RiverPeak5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma peak_bounds {s : State} (hm : mixed s) (hp : peak s) :
    (s.C-s.A)^2<4*disc s ∧ disc s≤5*s.B^2 ∧
    (5*s.A^2≤4*disc s ∨ 5*s.C^2≤4*disc s) := by
  obtain ⟨ha,hc⟩ := hm
  obtain ⟨hl,hr⟩ := hp
  have h₁ : -s.A*s.C≤4*s.B^2 := by
    have := mul_le_mul hl hr hc.le (le_trans (by omega) hl)
    nlinarith only [this,sq_abs s.B]
  unfold disc
  refine ⟨?_,by linarith,?_⟩
  · have ht := mul_pos (show 0<2*|s.B|+(s.A+s.C) by omega)
      (show 0<2*|s.B|-(s.A+s.C) by omega)
    nlinarith only [ht,sq_abs s.B]
  rcases le_total (-s.A) s.C with h|h
  · left
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h (neg_nonneg.mpr ha.le)]
  right
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h hc.le]

def bounded (n : ℕ) :=
  ∃ (x y : ℤ) (s : State) (l : List Bool), 0<x ∧ 0<y ∧ x^2+y^2≤(n:ℤ) ∧
    mixed s ∧ peak s ∧ (s.C-s.A)^2<4*(x*y) ∧ x*y≤5*s.B^2 ∧
    (5*s.A^2≤4*(x*y) ∨ 5*s.C^2≤4*(x*y)) ∧ disc s=x*y ∧
    l.length<2*(2*n.sqrt+1)^2 ∧ score n x y (run s l)

theorem bounded_iff (hn : n%8=7) : Good n ↔ bounded n := by
  constructor
  · intro hg
    obtain ⟨x,y,hx,hy,hd,hs⟩ := start_exists hn hg
    obtain ⟨s,hm,hD,hb,hw⟩ := peak_exists hd hs
    obtain ⟨l,hl,he⟩ := (Traverse.finite_iff ⟨hm.1.le,hm.2.le⟩ hD hd).mp hw
    have hh := peak_bounds hm hb
    rw [hD] at hh
    refine ⟨x,y,s,l,hx,hy,?_,hm,hb,hh.1,hh.2.1,hh.2.2,hD,hl,he⟩
    rcases he with h|h <;> linarith [sq_nonneg (run s l).A,sq_nonneg (run s l).C]
  rintro ⟨x,y,s,l,hx,hy,_,_,_,_,_,_,hd,_,he⟩
  exact he.good (mul_pos hx hy).le ((invariant_run s l).trans hd)

end FourSquareRefinement.River
