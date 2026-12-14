import StrictTest5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma nonsq (hn : 1<n) (hs : Squarefree n) (x : ℤ) : (n:ℤ)≠x^2 := by
  intro he
  have ht : n=x.natAbs^2 := by exact_mod_cast (show (n:ℤ)=(x.natAbs:ℤ)^2 by simpa)
  have hd := hs x.natAbs (by rw [← sq,← ht])
  have hu := Nat.isUnit_iff.mp hd
  rw [hu] at ht;norm_num at ht;omega

theorem all_iff (hn : 1<n) (hs : Squarefree n) : Good n ↔ pureTest n := by
  refine ⟨?_,pureTest.good⟩
  rintro ⟨x,y,z,w,hxy,hw,he,t,ht⟩
  rcases Nat.eq_zero_or_pos z with hz|hz
  · have hw' : w=0 := by have := le_abs_self w; have := neg_le_abs w; omega
    rw [hz,hw'] at he
    simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),add_zero] at he
    have hx : x≠0 := by
      intro h
      apply nonsq hn hs y
      simpa [h] using he
    apply of_strict (v:=⟨y,0,x,0,0⟩) _ hs
    · simp [Q]
    · change 0<(y:ℤ);omega
    · exact le_refl _
    · change (x:ℤ)≠0;omega
    simp [N,he,add_comm]
  rcases Nat.eq_zero_or_pos y with hy|hy
  · have hx : x=0 := by omega
    simp [hx,hy] at he
    have hw' : w≠0 := by
      intro h
      apply nonsq hn hs z
      simpa [h] using he
    apply of_strict (v:=⟨z,0,w,0,0⟩) _ hs
    · simp [Q]
    · exact (show 0<(z:ℤ) by omega)
    · exact le_refl _
    · exact hw'
    simpa [N] using he.symm
  apply of_strict (v:=⟨y,x,z,w,t⟩) _ hs
  · simp only [Q]
    rw [mul_comm (y:ℤ),ht,sq,sub_self]
  · exact (by omega : 0<(y:ℤ))
  · exact Nat.cast_nonneg _
  · exact (by omega : (z:ℤ)≠0)
  simp only [N,he]
  ring

end FourSquareRefinement.Avoid
