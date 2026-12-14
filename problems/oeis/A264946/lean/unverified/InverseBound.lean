namespace A264946Proof
open PowerSeries Finset
noncomputable section

lemma inverse_coefficient_bound (p : PowerSeries ℝ) (hp : constantCoeff p=0)
    (hb : ∀ n, ∑ k ∈ Finset.range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1) ≤ 1) :
    ∀ n, |coeff n ((1-p)⁻¹)|≤(7:ℝ)^n := by
  have hi := PowerSeries.mul_inv_cancel (1-p) (by simp [hp])
  have he : (1-p)⁻¹=1+p*(1-p)⁻¹ := by linear_combination hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,hp]
    | succ n =>
      have hn := congrArg (coeff (n+1)) he
      rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_mul_range,Finset.sum_range_succ'] at hn
      simp only [coeff_zero_eq_constantCoeff_apply,hp,zero_mul,add_zero] at hn
      rw [hn]
      calc
        |∑ k ∈ range (n+1), coeff (k+1) p*coeff (n+1-(k+1)) ((1-p)⁻¹)|
            ≤ ∑ k ∈ range (n+1), |coeff (k+1) p| *(7:ℝ)^(n+1-(k+1)) := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _)
        _ = (7:ℝ)^(n+1)*(∑ k ∈ range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k+1≤n+1 := by simpa using Finset.mem_range.mp hk
          rw [pow_sub₀ 7 (by norm_num) hkn]
          ring
        _ ≤ (7:ℝ)^(n+1) := by simpa using mul_le_mul_of_nonneg_left (hb n) (by positivity : 0≤(7:ℝ)^(n+1))

def betaMajorPolynomial : Polynomial ℝ :=
    27*Polynomial.X^2+78*Polynomial.X^3+216*Polynomial.X^4+432*Polynomial.X^5+
      240*Polynomial.X^6+864*Polynomial.X^7+512*Polynomial.X^9

def betaMajorP : PowerSeries ℝ := C 27*X^2+C 78*X^3+C 216*X^4+C 432*X^5+C 240*X^6+C 864*X^7+C 512*X^9

lemma betaMajor_budget (n : ℕ) :
    ∑ k ∈ range (n+1), |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) ≤ 1 := by
  have hc (k : ℕ) : |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) =
      (if k=1 then 27/7^2 else 0)+(if k=2 then 78/7^3 else 0)+
      (if k=3 then 216/7^4 else 0)+(if k=4 then 432/7^5 else 0)+
      (if k=5 then 240/7^6 else 0)+(if k=6 then 864/7^7 else 0)+(if k=8 then 512/7^9 else 0) := by
    rcases lt_or_ge k 9 with hk|hk
    · interval_cases k <;> (simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]; norm_num)
    · have h2 : k+1≠2 := by omega
      have h3 : k+1≠3 := by omega
      have h4 : k+1≠4 := by omega
      have h5 : k+1≠5 := by omega
      have h6 : k+1≠6 := by omega
      have h7 : k+1≠7 := by omega
      have h9 : k+1≠9 := by omega
      simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]
      simp [h2,h3,h4,h5,h6,h7,h9,show k≠1 by omega,show k≠2 by omega,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega,show k≠8 by omega]
  simp_rw [hc,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num

lemma betaMajor_inverse_bound (n : ℕ) : |coeff n ((1-betaMajorP)⁻¹)|≤(7:ℝ)^n :=
  inverse_coefficient_bound betaMajorP (by simp [betaMajorP,betaMajorPolynomial]) betaMajor_budget n
end
end A264946Proof
