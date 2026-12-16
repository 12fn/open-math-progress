import Mathlib
open Finset

lemma dyadic_reciprocal_sum_bound (n L : ℕ) :
    ∑ d ∈ Ico 1 (2 ^ L), n / d ≤ L * n := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
      have he : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by simp [pow_succ, Nat.mul_two]
      have hsplit := Finset.sum_Ico_consecutive (fun d => n / d) hp (by omega : 2 ^ L ≤ 2 ^ L + 2 ^ L)
      have hb : (∑ d ∈ Ico (2 ^ L) (2 ^ L + 2 ^ L), n / d) ≤ n := by
        calc
          _ ≤ ∑ d ∈ Ico (2 ^ L) (2 ^ L + 2 ^ L), n / 2 ^ L := by
            apply Finset.sum_le_sum
            intro d hd
            exact Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 hp
          _ = 2 ^ L * (n / 2 ^ L) := by simp
          _ ≤ n := Nat.mul_div_le _ _
      rw [he, Nat.add_mul, one_mul]
      omega

lemma sigma_le_dyadic_bound {n L : ℕ} (hn : n < 2 ^ L) :
    ArithmeticFunction.sigma 1 n ≤ L * n := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one]
  have hsub : n.divisors ⊆ Ico 1 (2 ^ L) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      lt_of_le_of_lt (Nat.divisor_le hd) hn⟩
  exact (Finset.sum_le_sum_of_subset hsub).trans (dyadic_reciprocal_sum_bound n L)
