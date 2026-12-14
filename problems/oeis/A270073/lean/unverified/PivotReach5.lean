import PivotSigns5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

open River
theorem reach {s : State} {n : ℕ} {x y : ℤ} (hg : pivot g=1)
    (he : score n x y (change s g)) :
    ∃ t : State, (t=s ∨ t=⟨s.A,-s.B,s.C⟩) ∧ success n x y t := by
  obtain ⟨a,b,c,d⟩ := g
  change a*b-c*d=1 at hg
  obtain ⟨t,ht,h₁,h₂⟩ := abs_action s hg
  unfold score at he
  rw [h₁,h₂] at he
  refine ⟨t,ht,?_⟩
  rcases unit_abs (.inl hg) with h|h
  · obtain ⟨l,hl⟩ := build_action t |a| |b| |c| |d| (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) h
    exact ⟨l,by rw [hl];exact he⟩
  obtain ⟨l,hl⟩ := build_action t |d| |c| |b| |a| (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (by linarith only [h])
  exact ⟨l,by rw [hl];exact Or.symm he⟩

def search (n : ℕ) :=
  ∃ (x y e k h : ℤ) (s : State), 0<x*y ∧ e*k≠0 ∧ 2*|h|≤|e| ∧
    5*(e*k)^2≤4*(x*y) ∧ River.disc s=x*y ∧
    base x y ⟨e,k,0,h⟩=scaled (e*k) s ∧ success n x y s

theorem search_iff {n : ℕ} (hn : n%8=7) : Good n ↔ search n := by
  constructor
  · intro h
    obtain ⟨x,y,e,k,h,s,g,hp,hm,hh,hw,hg,hd,he,hs⟩ := (triangular_iff hn).mp h
    obtain ⟨t,ht,hwit⟩ := reach hg hs
    rcases ht with rfl|rfl
    · exact ⟨x,y,e,k,h,t,hp,hm,hh,hw,hd,he,hwit⟩
    refine ⟨x,y,e,k,-h,_,hp,hm,by rwa [abs_neg],hw,?_,?_,hwit⟩
    · simpa [River.disc] using hd
    simp only [base,scaled,Sector.left,Sector.right,Sector.cross,State.mk.injEq] at he ⊢
    obtain ⟨h₁,h₂,h₃⟩ := he
    exact ⟨h₁,by linarith,by rw [neg_sq];exact h₃⟩
  rintro ⟨x,y,e,k,h,s,hp,_,_,_,hd,_,l,hs⟩
  exact hs.good hp.le ((invariant_run s l).trans hd)

end FourSquareRefinement.PivotMin
