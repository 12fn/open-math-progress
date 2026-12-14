import Mathlib

namespace OMA.S_oeis_a260120
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ebe82fb626669af723c415457da375741c46507/statements/oeis-a260120.lean#L26-L27 (via LTS Wiki)
def S (m : ℤ) (n : ℕ) : Set ℤ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ x = (Nat.nth Nat.Prime (k * n - 1) : ℤ) + m}
end OMA.S_oeis_a260120

namespace OMA.R_oeis_a260120_R1
open OMA.S_oeis_a260120
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ebe82fb626669af723c415457da375741c46507/reductions/oeis-a260120.R1.lean#L22-L23 (via LTS Wiki)
def H2 : Prop :=
  ∀ a b c m : ℤ, 0 < a → Int.gcd (Int.gcd a b) (c - m) = 1 → c % 2 = ((a + b + 1) * (m + 1)) % 2 → ¬ IsSquare (b ^ 2 - 4 * a * (c - m)) → ¬ (3 : ℤ) ∣ (Int.gcd (a * m - b) (b ^ 2 + b - a * c - 1) : ℤ) → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ S m n, ∃ y ∈ S m n, a * x ^ 2 + b * x + c = y

lemma h2_square_shift (h : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x ∈ S (-1) n, x ^ 2 ∈ S (-1) n := by
  obtain ⟨x, hx, y, hy, he⟩ :=
    h 1 0 0 (-1) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) n hn
  simp only [one_mul, zero_mul, add_zero] at he
  exact ⟨x, hx, he.symm ▸ hy⟩

theorem h2_implies_landau (h : H2) :
    {q : ℕ | Nat.Prime q ∧ ∃ t : ℕ, q = t ^ 2 + 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x, _, j, hj, he⟩ := h2_square_shift h (B + 2) (by omega)
  let i := j * (B + 2) - 1
  have hpr : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth Nat.Prime i, ⟨Nat.nth_mem_of_infinite hpr i, x.natAbs, ?_⟩, ?_⟩
  · change x ^ 2 = (Nat.nth Nat.Prime i : ℤ) + -1 at he
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    omega
  · apply lt_of_lt_of_le _ ((Nat.nth_strictMono hpr).id_le i)
    have hmul := Nat.mul_le_mul_right (B + 2) hj
    dsimp [i]
    omega

end OMA.R_oeis_a260120_R1
