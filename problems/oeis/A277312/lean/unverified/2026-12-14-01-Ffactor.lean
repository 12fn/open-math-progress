import Fall
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def logShare (l : ℕ) := Real.log l / ((l-1:ℕ):ℝ)

lemma logShare_sum {Q : ℕ} (hQ : 0 < Q) :
    Real.log Q - 1 ≤ ∑ l ∈ Nat.primesLE Q, logShare l := by
  have h1 := Stirling.le_log_factorial_stirling hQ.ne'
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h3 := log_nat_nonneg Q
  rw [OMA.TotientPrimePairs.factorial_factorization_log] at h1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hQ : 0 < (Q:ℝ))
  rw [mul_sum]
  refine le_trans (b:=∑ l ∈ Nat.primesLE Q,
    (Q.factorial.factorization l : ℝ) * Real.log l) (by linarith) ?_
  apply sum_le_sum
  intro l hl
  have hp := (Nat.mem_primesLE.mp hl).2
  have hl0 : 0 < l-1 := by have := hp.two_le; omega
  have hm : (Q.factorial.factorization l : ℝ) * (↑(l-1:ℕ):ℝ) ≤ Q := by
    exact_mod_cast (Nat.le_div_iff_mul_le hl0).mp (Nat.factorization_factorial_le_div_pred hp Q)
  unfold logShare
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (log_nat_nonneg l)]

lemma logShare_small {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    Real.log Q - 2 ≤ ∑ l ∈ (Nat.primesLE Q).erase e, logShare l := by
  have h := logShare_sum hQ
  by_cases he : e ∈ Nat.primesLE Q
  · rw [sum_erase_eq_sub he]
    have hp := (Nat.mem_primesLE.mp he).2
    have h2 := hp.two_le
    have h3 : 0 < e-1 := by omega
    have hs : logShare e ≤ 1 := by
      rw [logShare,div_le_one (by positivity),Nat.cast_sub (by omega),Nat.cast_one]
      exact Real.log_le_sub_one_of_pos (by positivity)
    linarith
  · rw [erase_eq_of_notMem he]
    linarith

lemma Sound.full_mertens {l X : ℕ} (hl : l.Prime) {Q : ℝ} (hq : 2 ≤ Q)
    (h : Sound Q l) (hx : 3 ≤ X) (hsize : Q^16 ≤ Real.log X) :
    Real.log (Real.log X) / ((l-1:ℕ):ℝ) - (15 + 12 * Real.log Q) ≤
      mass ((Nat.primesLE X).filter (fun p => p%l=1)) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have h0 : 0 < Q := by linarith
  have hg := Erdos980Mertens.mertens_of_estimate hl
    (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) X (by exact_mod_cast hx) (by
      intro s hs hs' he
      refine h.logsum hl hq hs hs' ?_
      rw [he,testPoint]
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hsize) _)
  rw [Nat.floor_natCast,one_div,inv_mul_eq_div] at hg
  have h1 : 1 ≤ ((l-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ l-1 by have := hl.two_le; omega)
  have h2 : (0:ℝ) < ((l-1:ℕ):ℝ) := by linarith
  have h4 : (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) / ((l-1:ℕ):ℝ) ≤
      1 + 12 * Real.log Q := by
    rw [div_le_iff₀ h2]
    linarith [Real.log_two_lt_d9]
  exact le_trans (by linarith only [h4]) hg
#print axioms logShare_small
end OMA.A277312
