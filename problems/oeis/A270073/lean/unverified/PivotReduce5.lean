import PivotAct5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

open River

lemma reverse_change (s : State) (hg : pivot g=1) :
    change (change s g) (inv g)=s := by
  have he : change (change s g) (inv g)=scaled (pivot g^2) s := by
    simp only [change,inv,scaled,pivot,State.mk.injEq]
    and_intros <;> ring
  rw [he,hg]
  cases s;simp [scaled]

def triangular (n : ℕ) :=
  ∃ (x y e k h : ℤ) (s : State) (g : Spin), 0<x*y ∧ e*k≠0 ∧ 2*|h|≤|e| ∧
    5*(e*k)^2≤4*(x*y) ∧ pivot g=1 ∧ River.disc s=x*y ∧
    base x y ⟨e,k,0,h⟩=scaled (e*k) s ∧ score n x y (change s g)

theorem triangular.good {n : ℕ} (h : triangular n) : Good n := by
  obtain ⟨x,y,e,k,h,s,g,hp,_,_,_,hg,hd,_,he⟩ := h
  exact he.good hp.le (by rw [discriminant,hg,hd];ring)

theorem triangular_iff {n : ℕ} (hn : n%8=7) : Good n ↔ triangular n := by
  refine ⟨?_,triangular.good⟩
  intro h
  obtain ⟨v,hq,hx,he⟩ := pointOfGood h
  have hs := not_square (by omega : v.N%8=7) hq
  have hp : 0<v.x*v.y := hx.lt_of_ne (fun h => hs ⟨0,by rw [← h,mul_zero]⟩)
  obtain ⟨f,hf,hm,h₁,_⟩ := bound hq hp hs
  obtain ⟨e,k,h,u,hd,hw,hu,ht⟩ := triangle hm
  refine ⟨v.x,v.y,e,k,h,change (matrix v) u,inv u,hp,by rwa [hd],hw,
    by rwa [hd],(inv_det u).trans hu,?_,?_,?_⟩
  · rw [discriminant,hu]
    simp only [River.disc,matrix]
    unfold Point.Q at hq
    linarith
  · rw [← ht,basis_change,convert hf,scaled_change,hd]
  rw [reverse_change _ hu]
  left
  simp only [matrix]
  rw [← he,Point.N]
  ring

end FourSquareRefinement.PivotMin
