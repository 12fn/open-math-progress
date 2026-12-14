import SatDiv5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

open Spin Clifford
lemma fixed_pair {f : Spin} (h : Holds f u w) (ho : ¬paired f) :
    ∃ b b' : Point, ∃ A B C D : ℤ, b.disc b'=f.K ∧ u=b.comb b' A B ∧ w=b.comb b' C D := by
  obtain ⟨b,b',E,he,hf⟩ := fullExists f
  have ht : b.disc b'=f.K := hf.2.2.1.trans (he.resolve_left (fun he => notFour ho ⟨_,he.symm⟩))
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨A,B,hu⟩ := hf.2.2.2 _ h₁
    obtain ⟨C,D,hw⟩ := hf.2.2.2 _ h₂
    exact ⟨b,b',A,B,C,D,ht,hu.symm,hw.symm⟩
  obtain ⟨A,B,hu⟩ := hf.2.2.2 _ h₁
  obtain ⟨C,D,hw⟩ := hf.2.2.2 _ h₂
  have comb_ex (A B : ℤ) :
      (exchangePoint b).comb (exchangePoint b') A B=exchangePoint (b.comb b' A B) := by
    simp only [comb,exchangePoint,Point.mk.injEq]
    and_intros <;> first | trivial | ring
  refine ⟨exchangePoint b,exchangePoint b',A,B,C,D,(exchange_det b b').trans ht,?_,?_⟩
  · rw [comb_ex,hu,exchangeTwice]
  rw [comb_ex,hw,exchangeTwice]

end FourSquareRefinement.Shortest
