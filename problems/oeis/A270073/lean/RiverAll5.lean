import RiverTraverse5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def model (n : ℕ) :=
  ∃ (x y : ℤ) (s : State) (l : List Bool), 0<x ∧ 0<y ∧ x^2+y^2≤(n:ℤ) ∧
    mixed s ∧ small s ∧ 5*s.B^2≤x*y ∧ disc s=x*y ∧
    l.length<2*(2*n.sqrt+1)^2 ∧ score n x y (run s l)

lemma small_bound {s : State} (h : small s) : 5*s.B^2≤disc s := by
  have h₁ : 0≤2*|s.B| := by positivity
  have ht := mul_le_mul h.1 h.2 h₁ (h₁.trans h.1)
  unfold disc
  nlinarith only [ht,sq_abs s.B]

theorem model.good (h : model n) : Good n := by
  obtain ⟨x,y,s,l,hx,hy,_,_,_,_,hd,_,he⟩ := h
  exact he.good (mul_pos hx hy).le ((invariant_run s l).trans hd)

theorem model_iff (hn : n%8=7) : Good n ↔ model n := by
  refine ⟨?_,model.good⟩
  intro hg
  obtain ⟨x,y,hx,hy,hd,hs⟩ := start_exists hn hg
  obtain ⟨s,hm,hD,hb,hw⟩ := small_exists hd hs
  obtain ⟨l,hl,he⟩ := (Traverse.finite_iff ⟨hm.1.le,hm.2.le⟩ hD hd).mp hw
  refine ⟨x,y,s,l,hx,hy,?_,hm,hb,(small_bound hb).trans_eq hD,hD,hl,he⟩
  rcases he with h|h <;> linarith [sq_nonneg (run s l).A,sq_nonneg (run s l).C]

lemma unit_sufficient (hx : 0≤x) (hy : 0≤y) (h : unitTest n x y) : Good n := by
  obtain ⟨l,hl⟩ := unit_iff.mp h
  exact from_list (mul_nonneg hx hy) l hl

end FourSquareRefinement.River
