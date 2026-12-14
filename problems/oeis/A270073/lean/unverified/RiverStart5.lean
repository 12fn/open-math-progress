import RiverDescent5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

theorem start_exists (hn : n%8=7) (hg : Good n) :
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ ¬IsSquare (x*y) ∧ HasStart n x y := by
  obtain ⟨x,y,z,w,_,_,he,t,ht⟩ := hg
  let v : Point := ⟨x,y,z,w,t⟩
  have hv : v.N=(n:ℤ) := he.symm
  have hq : v.Q=0 := by simp [v,Point.Q,ht,sq]
  have h : ¬IsSquare ((x:ℤ)*y) := Sector.not_square (by omega) hq
  have hx : 0<(x:ℤ) := by
    by_contra! ho
    have hh : x=0 := by omega
    exact h ⟨0,by simp [hh]⟩
  have hy : 0<(y:ℤ) := by
    by_contra! ho
    have hh : y=0 := by omega
    exact h ⟨0,by simp [hh]⟩
  refine ⟨x,y,hx,hy,h,?_⟩
  let s : State := ⟨z,|t|,2*w⟩
  have hd : disc s=(x:ℤ)*y := by
    unfold disc s
    dsimp
    rw [sq_abs,sq,← ht];ring
  have hs : success n x y s := by
    refine ⟨[],.inl ?_⟩
    change 4*((n:ℤ)-(x:ℤ)^2-(y:ℤ)^2)=4*(z:ℤ)^2+(2*w)^2
    rw [he];ring
  obtain ⟨ha,hc⟩ := nonzero (show ¬IsSquare (disc s) by rwa [hd])
  have ha' : 0<s.A := lt_of_le_of_ne (Nat.cast_nonneg _) ha.symm
  rcases lt_or_gt_of_ne hc with hh|hh
  · exact opposite_start hs hd (.inr ⟨ha',hh⟩)
  exact descend h (mul_pos hx hy) s hs hd ha' hh (abs_nonneg _)

end FourSquareRefinement.River
