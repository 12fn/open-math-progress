import Mathlib

namespace A189760Salvage

-- The defining sum in OMA.S_oeis_a189760.arithmeticDerivative.
noncomputable def D (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

@[simp] theorem D_zero : D 0 = 0 := by simp [D]

@[simp] theorem D_one : D 1 = 0 := by simp [D]

theorem D_prime {p : ℕ} (hp : p.Prime) : D p = 1 := by
  simp [D, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

@[simp] theorem D_five : D 5 = 1 := D_prime (by norm_num)

theorem iterate_zero (n : ℕ) : D^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, D_zero]

theorem tail_one {n m : ℕ} (h : D^[n] m = 5) : D^[n + 1] m = 1 := by
  rw [Function.iterate_succ_apply', h, D_five]

theorem tail_zero {n m : ℕ} (h : D^[n] m = 5) : D^[n + 2] m = 0 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply', tail_one h, D_one]

end A189760Salvage
