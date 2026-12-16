import SmallK5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

variable {p : ℕ} [Fact p.Prime]

lemma five (hr : p%40=31 ∨ p%40=39) : IsSquare (5:ZMod p) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p:=5) (q:=p) (by decide) (by omega)
  have hh : IsSquare (p:ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases (show p%5=1 ∨ p%5=4 by omega) with he|he
    · exact ⟨1,by rw [he]; norm_num⟩
    exact ⟨2,by rw [he]; norm_num⟩
  simpa using h.mp hh

lemma low_square (hr : p%40=31 ∨ p%40=39) (h : 0<f.K) (hl : f.K≤10) :
    IsSquare (f.K:ZMod p) := by
  have h₂ : IsSquare (2:ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
  have h₅ := five hr
  have h₄ : IsSquare (4:ZMod p) := ⟨2,by norm_num⟩
  have h₈ : IsSquare (8:ZMod p) := by rw [show (8:ZMod p)=2*4 by ring];exact h₂.mul h₄
  have h₁₀ : IsSquare (10:ZMod p) := by rw [show (10:ZMod p)=2*5 by ring];exact h₂.mul h₅
  rcases low_table h hl with he|he|he|he|he|he <;> rw [he] <;> push_cast
  · exact ⟨1,by simp⟩
  · exact h₂
  · exact h₄
  · exact h₅
  · exact h₈
  exact h₁₀

end FourSquareRefinement.Clifford
