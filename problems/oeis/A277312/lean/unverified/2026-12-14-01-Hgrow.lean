import Hbias
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def dropLog (k : ℕ) := Real.log k - Real.log (carmichael k)

lemma drop_step {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (ho : q ≠ 2)
    (hs : Squarefree (m*q)) :
    dropLog (m*q) ≤ dropLog m + (1 + Real.log ((q-1).gcd (carmichael m))) := by
  have hp := hq.pos
  have h1 : 0 < q-1 := by have := hq.two_le; omega
  have h2 := lam_pos hm
  have h3 := Nat.gcd_pos_of_pos_left (carmichael m) h1
  have h4 := lam_pos (Nat.mul_pos hm hp)
  have he : (q-1).gcd (carmichael m) * carmichael (m*q) = carmichael m * (q-1) := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs),lam_prime hq ho,Nat.gcd_comm,
      Nat.gcd_mul_lcm]
  have he' := congrArg (fun x : ℕ => Real.log x) he
  simp only [Nat.cast_mul] at he'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity)] at he'
  have hq' := Real.log_le_log (by positivity : (0:ℝ) < q)
    (Nat.cast_le.mpr (show q ≤ 2*(q-1) by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at hq'
  rw [dropLog,dropLog,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith only [he',hq',Real.log_two_lt_d9]

noncomputable def cappedWeight (D b : ℝ) (R k : ℕ) :=
  if radLog R (carmichael k) ≤ D * R * Real.log R then
    factorWeight (b / Real.log R) k else 0

lemma capped_nn (D b : ℝ) (R k : ℕ) : 0 ≤ cappedWeight D b R k := by
  unfold cappedWeight
  split
  · exact factorWeight_nn _ _
  · exact le_rfl

lemma rad_mono {m k : ℕ} (hd : m ∣ k) (hk : 0 < k) (R : ℕ) :
    radLog R (carmichael m) ≤ radLog R (carmichael k) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
    (Nat.primeFactors_mono (carmichael_dvd hd) (lam_pos hk).ne')) (fun _ _ _ => log_nat_nonneg _)

lemma capped_grow {D b : ℝ} {R m q : ℕ} (hb : 0 < b) (hm : 0 < m) (hq : q.Prime)
    (ho : q ≠ 2) (hs : Squarefree (m*q)) :
    cappedWeight D b R (m*q) ≤ cappedWeight D b R m * biased R b (carmichael m) q := by
  have hp := hq.pos
  by_cases hh : radLog R (carmichael (m*q)) ≤ D*R*Real.log R
  · have h0 := Nat.mul_pos hm hp
    have h1 := (rad_mono (dvd_mul_right m q) h0 R).trans hh
    rw [cappedWeight,if_pos hh,cappedWeight,if_pos h1,factorWeight_eq h0,
      factorWeight_eq hm,biased,div_mul_div_comm,← Nat.cast_mul,← Real.exp_add,← mul_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (drop_step hm hq ho hs)
        (div_nonneg hb.le (log_nat_nonneg _)))) (by positivity)
  · rw [cappedWeight,if_neg hh]
    exact mul_nonneg (capped_nn _ _ _ _) (by unfold biased; positivity)
#print axioms capped_grow

end OMA.A277312
