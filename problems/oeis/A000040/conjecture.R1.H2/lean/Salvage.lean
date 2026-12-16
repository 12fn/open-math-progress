import FormalConjecturesUtil

/-! A direct implication from the Ordowski tail to Cramér's conjecture.
Only the two definitions are reproduced so the implication can be checked independently. -/

-- Definition from FormalConjectures/OEIS/40.lean
namespace OeisA40
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => Nat.nth Nat.Prime n'

end OeisA40

-- Definition from reductions/OeisA40.conjecture.R1.lean
namespace OMA.R_OeisA40_conjecture_R1
def H2 : Prop :=
  ∀ n : ℕ, 3000000 < n →
    Real.log (Real.log (OeisA40.a (n + 1) : ℝ)) - Real.log (Real.log (OeisA40.a n : ℝ)) < 1 / (n : ℝ)

end OMA.R_OeisA40_conjecture_R1

namespace OrdowskiBarrier

open Real Filter OMA.R_OeisA40_conjecture_R1
open scoped Asymptotics

lemma sub_le_mul_log_sub_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (log y - log x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h
  linarith only [h]

/-- A convenient explicit consequence of the elementary bounds on Chebyshev's ψ. -/
lemma nth_prime_upper {n : ℕ} (hn : 1000 ≤ (n : ℝ)) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 1.46 * n * log (Nat.nth Nat.Prime n) := by
  let q := Nat.nth Nat.Prime n
  have hq : 2 ≤ q := (Nat.prime_nth_prime n).two_le
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq'
  have hlo : 0 ≤ log q := by linarith only [hlog, Real.log_two_gt_d9]
  have h := (Chebyshev.psi_ge (q - 1)).trans (Chebyshev.psi_le_primeCounting_mul_log (q - 1))
  have hc : Nat.primeCounting (q - 1) = n :=
    (Nat.primeCounting_sub_one q).trans (Nat.primeCounting'_nth_eq n)
  rw [hc, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_add_cancel] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith : 0 < (q : ℝ) - 1) (sub_le_self _ zero_le_one))
    (Nat.cast_nonneg n))
  change (q : ℝ) ≤ 1.46 * n * log q
  linarith only [h', hlog,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right hn hlo, hlo]

lemma gap_of_loglog {p q n : ℝ} (hp : 1 < p) (hq : 1 < q) (hn : 1000 ≤ n)
    (hcount : q ≤ 1.46 * n * log q)
    (h : log (log q) - log (log p) < 1 / n) :
    q - p < 3 / 2 * (log p) ^ 2 := by
  have hn' : 0 < n := by linarith
  have lp := Real.log_pos hp
  have lq := Real.log_pos hq
  have hdiff : log q - log p < log q / n := by
    rw [← mul_one_div]
    exact (sub_le_mul_log_sub_log lp lq).trans_lt (mul_lt_mul_of_pos_left h lq)
  have hratio : log q ≤ 1.01 * log p := by
    have hsmall := div_le_div_of_nonneg_left lq.le (by norm_num : (0 : ℝ) < 1000) hn
    linarith only [hdiff, hsmall, lp]
  calc
    q - p ≤ q * (log q - log p) :=
      sub_le_mul_log_sub_log (by linarith) (by linarith)
    _ < q * (log q / n) := mul_lt_mul_of_pos_left hdiff (by linarith)
    _ ≤ (1.46 * n * log q) * (log q / n) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 1.46 * (log q)^2 := by field_simp
    _ ≤ 1.46 * (1.01 * log p)^2 := by gcongr
    _ < 3 / 2 * (log p)^2 := by nlinarith only [sq_pos_of_pos lp]

/-- The zero-based gap at index k starts at the OEIS prime a(k+1). -/
theorem gap_bound_of_H2 (h : H2) (k : ℕ) (hk : 3000000 ≤ k) :
    (primeGap k : ℝ) < 3 / 2 * (log (Nat.nth Nat.Prime k)) ^ 2 := by
  have hmono : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)).le
  rw [primeGap, Nat.cast_sub hmono]
  have hn : (1000 : ℝ) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast (show 1000 ≤ k + 1 by omega)
  exact gap_of_loglog (by exact_mod_cast (Nat.prime_nth_prime k).one_lt)
    (by exact_mod_cast (Nat.prime_nth_prime (k + 1)).one_lt) hn
    (nth_prime_upper hn) (h (k + 1) (by omega))

/-- H2 implies the big-O statement of Cramér's conjecture. -/
theorem cramer_of_H2 (h : H2) :
    (fun k : ℕ => (primeGap k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k)) ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (3 / 2)
  filter_upwards [eventually_ge_atTop 3000000] with k hk
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sq_nonneg (Real.log (Nat.nth Nat.Prime k)))]
  exact (gap_bound_of_H2 h k hk).le

end OrdowskiBarrier

#print axioms OrdowskiBarrier.cramer_of_H2
