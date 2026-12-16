import QBuild4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]
theorem from_useful (hp : p%8=7) (hu : useful p q) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : 7*q<p
    · obtain ⟨x,y,s⟩ := produce hu.1 hu.2.1 hu.2.2.1
      by_cases hs : IsSquare (form x y:ZMod p)
      · rcases lower hp hu h s hs with ⟨l,he,hl⟩|⟨l,he,hl⟩
        · exact by_split hp h he hl
        obtain ⟨m,hm,hm',hg⟩ := ih l hl he
        exact ⟨m,hm,by omega,hg⟩
      obtain ⟨m,hm,hm',hg⟩ := build hp h s hs
      exact ⟨m,hm,by omega,hg⟩
    exact ⟨p,(Fact.out : p.Prime).pos,by have := hu.1.two_le;omega,
      ofTwoSquares (u:=p) (v:=0) (by ring)⟩

lemma neg_three (hq : q.Prime) (hr : q%24=7) : IsSquare (-3:ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p:=q) (q:=3) (by omega) (by decide) (by omega)
  have hs : IsSquare (q:ZMod 3) := by
    rw [← ZMod.natCast_mod q 3,show q%3=1 by omega]
    exact ⟨1,by simp⟩
  have hn : ¬IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff];omega
  have ht := (Fractions.sqSign hn (↑(3:ℕ))).resolve_left (mt he.mp (not_not.mpr hs))
  simpa using ht

theorem extra (hp : p%8=7) (hq : q.Prime) (hr : q%24=7) (hn : ¬IsSquare (q:ZMod p)) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) :=
  from_useful hp ⟨hq,by omega,neg_three hq hr,hn⟩

theorem constraint (h : MinimalFailure p m) (hq : q.Prime) (hr : q%24=7)
    (hb : 14*q≤ m) : IsSquare (q:ZMod p) := by
  have ht := h.residual.prime_case Fact.out
  by_contra hn
  obtain ⟨k,hk,hu,hg⟩ := extra (by omega) hq hr hn
  exact (not_lt_of_ge (hb.trans (h.least.least k hk hg))) hu


end FourSquareRefinement.QuarticEdge
