import ShortScale
open Finset OMA.S_oeis_a268298
namespace A268298

def shortMod (L : ℕ) := Nat.gcd 81 (9*(harmonicBase/L))

set_option maxHeartbeats 4000000 in
lemma short_test : ∀ l : Fin 69, 23 ≤ l.val →
    ¬ shortMod l.val ∣ (∑ j ∈ range l.val, harmonicBase/(j+1)) := by decide +kernel

lemma short_bound {p k r i : ℕ} (hp : 5 ≤ p) (hl : 2*p^r < 3*3^(k+1))
    (hi : i+3 ≤ r) : 27*p^i ≤ 3^(k+1) := by
  have h := Nat.pow_le_pow_right (show 0 < p by omega) hi
  rw [pow_add] at h
  have h' := Nat.mul_le_mul_left (p^i) (Nat.pow_le_pow_left hp 3)
  omega
