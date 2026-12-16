import Hsharp
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

lemma theta_prime_sum (Q : ℕ) :
    ∑ l ∈ Nat.primesLE Q, Real.log l ≤ 3 * Q := by
  have he : Nat.primesLE Q = (Ioc 0 Q).filter Nat.Prime := by
    ext l
    rw [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
  rw [Chebyshev.theta,Nat.floor_natCast,← he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (by positivity))

lemma prime_log_upper {Q : ℕ} (hQ : 0 < Q) :
    (∑ p ∈ Nat.primesLE Q, Real.log p / p) ≤ Real.log Q + 3 := by
  have hf : Real.log (Q.factorial : ℝ) ≤ Q * Real.log Q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow Q)
  rw [factorial_factorization_log] at hf
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hQ : (0:ℝ) < Q)
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ Nat.primesLE Q,
    ((Q.factorial.factorization p : ℝ) * Real.log p + Real.log p)) ?_ ?_
  · apply sum_le_sum
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    have h0 := hpr.pos
    have h : (Q:ℝ) / p ≤ (Q.factorial.factorization p : ℝ)+1 := by
      rw [div_le_iff₀ (by positivity)]
      have hd := (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self (Q / p))
      exact_mod_cast hd.le.trans
        (Nat.mul_le_mul_right p (Nat.succ_le_succ (factorial_factorization_ge_div Q p hpr)))
    rw [← add_one_mul,← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right h (log_nat_nonneg _)
  · rw [sum_add_distrib]; linarith [theta_prime_sum Q]

lemma share_error {l : ℕ} (hl : l.Prime) :
    logShare l ≤ Real.log l / l + 1 / (l:ℝ) := by
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have h0 : 0 < (l:ℝ) := by linarith
  have h1 : 0 < (l:ℝ)-1 := by linarith
  rw [logShare,Nat.cast_sub hl.one_lt.le,Nat.cast_one,← add_div]
  field_simp
  linarith [Real.log_le_sub_one_of_pos h0]

lemma logShare_upper {Q : ℕ} (hQ : 2 ≤ Q) :
    ∑ l ∈ Nat.primesLE Q, logShare l ≤ Real.log Q + Real.log (1+Real.log Q) + 9 := by
  refine (sum_le_sum (s:=Nat.primesLE Q) fun l hl => share_error (Nat.mem_primesLE.mp hl).2).trans ?_
  rw [sum_add_distrib]
  linarith only [prime_log_upper (show 0 < Q by omega),prime_mass_upper hQ]
#print axioms logShare_upper

end OMA.A277312
