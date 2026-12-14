import Mathlib
namespace OMA.S_oeis_a243890
 def f (n : ℕ) : ℕ := 2 * n ^ 2 + 38 * n + 17
end OMA.S_oeis_a243890
open OMA.S_oeis_a243890
namespace A243890
lemma square_identity (n : ℕ) : 2 * f n + 327 = (2 * n + 19) ^ 2 := by
  simp only [f]
  ring
lemma f_strictMono : StrictMono f := by
  intro a b h
  dsimp [f]
  nlinarith [sq_nonneg (b-a : ℤ)]
lemma f_eq_521_iff (n : ℕ) : f n = 521 ↔ n = 9 := by
  have h : f 9 = 521 := by norm_num [f]
  rw [← h, f_strictMono.injective.eq_iff]
lemma f_lower (n : ℕ) : 17 ≤ f n := by
  dsimp [f]
  omega
lemma f_mod_four (n : ℕ) : f n % 4 = 1 := by
  omega
end A243890
