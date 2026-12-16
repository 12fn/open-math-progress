import Stripe
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

def mass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a%1024 + mass k (a/1024)

theorem mass_le (k a : ℕ) : mass k a ≤ a := by
  induction k generalizing a with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass]
    have := ih (a/1024)
    omega

theorem score_le (L A : ℕ) : score L A ≤ mass (4*L) A := by
  induction L generalizing A with
  | zero => simp [score,slot,stripe,unitSum,mass]
  | succ L ih =>
    specialize ih (A / 1099511627776)
    rw [Nat.mul_succ, mass, mass, mass, mass]
    simp only [score,Nat.shiftRight_eq_div_pow] at ih ⊢
    have h₀ := slot_le A L
    have h₁ := slot_le (A / 2^10) L
    have h₂ := slot_le (A / 2^20) L
    have h₃ := slot_le (A / 2^30) L
    simp only [Nat.div_div_eq_div_mul] at *
    norm_num at *
    omega

end A262954.Pack
