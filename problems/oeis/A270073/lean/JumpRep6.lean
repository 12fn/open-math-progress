import JumpDescent6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

structure Rep (n : ℕ) (x y : ℤ) (s : State) : Prop where
  pos : 0<x*y
  ns : ¬IsSquare (x*y)
  hd : disc s=x*y
  he : 4*((n:ℤ)-x^2-y^2)=4*s.A^2+s.C^2
  hs : 2*|s.A|≤ s.C

lemma Rep.good (h : Rep n x y s) : Good n :=
  River.score.good (s:=s) (.inl h.he) h.pos.le h.hd

lemma Rep.exists_of_good (hn : n%8=7) (h : Good n) :
    ∃ (x y : ℤ) (s : State), 0<x ∧ x≤y ∧ Rep n x y s := by
  obtain ⟨x,y,z,w,hxy,hw,he,t,ht⟩ := h
  let v : Point := ⟨x,y,z,w,t⟩
  have hv : v.N=n := he.symm
  have hq : v.Q=0 := by simp [v,Point.Q,ht,sq]
  have hs : ¬IsSquare ((x:ℤ)*y) := Sector.not_square (by omega) hq
  have hx : 0<(x:ℤ) := by
    by_contra! ho
    have hh : x=0 := by omega
    exact hs ⟨0,by simp [hh]⟩
  refine ⟨x,y,⟨w,t,2*z⟩,hx,by omega,mul_pos hx (by omega),hs,?_,?_,?_⟩
  · simp only [disc,sq,← ht];ring
  · dsimp;rw [he];ring
  dsimp;omega

lemma root_bound (h : a^2≤(n:ℤ)) : |a|≤n.sqrt := by
  rw [← Int.natCast_natAbs]
  have h₁ : (a.natAbs:ℤ)^2≤(n:ℤ) := by simpa using h
  exact_mod_cast (Nat.le_sqrt.mpr (by rw [← sq];exact_mod_cast h₁ : a.natAbs*a.natAbs≤n))

end FourSquareRefinement.Nearest
