import QBinary4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]

lemma build (hp : p%8=7) (h : 7*q<p) (s : Sample q x y)
    (hs : ¬IsSquare (form x y:ZMod p)) :
    ∃ m : ℕ, 0< m ∧ m<5*q ∧ Good (p*m) := by
  have h₀ : ¬IsSquare (-1:ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff];omega
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr hp)
  have hd : IsSquare (-((2*form x y:ℤ):ZMod p)) := by
    push_cast
    rw [← mul_neg]
    exact h₂.mul ((Fractions.sqSign h₀ _).resolve_left hs)
  have ht : len x y ^ 2 ≤ 2*form x y := by unfold len form;nlinarith [sq_nonneg (x^2-2*y^2)]
  have hq : 7*(q:ℤ)<p := by exact_mod_cast h
  have hl : 0<len x y := by nlinarith [len_ge x y,f_le x y,s.pos]
  have hu : len x y<p := by nlinarith [s.lim,Int.natCast_nonneg q]
  have ha : len x y*(2*len x y)=2*form x y+(-2*x*y)^2 := by rw [f_eq];ring
  obtain ⟨v,u,m,hm,hb,he⟩ := small_form hl hu (by linarith [s.pos]) ha hd
  have hm' : m<5*(q:ℤ) := by nlinarith [s.lim,Int.natCast_nonneg q]
  refine ⟨m.toNat,by omega,by omega,?_⟩
  apply ofInt (x*u-y*v) (x*u-y*v) (x*v) (2*y*u) (x*u+y*v)
  · exact mul_self_nonneg _
  · rw [Nat.cast_mul,Int.toNat_of_nonneg hm.le,he,len];ring
  ring

lemma by_split (hp : p%8=7) (h : 7*q<p) (he : Sieve.Eligible p l) (hl : l<7*q) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) := by
  have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
  obtain ⟨a,b,ha,hb⟩ := Sieve.leastEdge h₂ he
  obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) ha (by omega)
  exact ⟨m,hm,by omega,ofZeroCross hz⟩


end FourSquareRefinement.QuarticEdge
